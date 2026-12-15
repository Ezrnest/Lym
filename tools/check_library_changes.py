"""Change one published dependency while keeping the customer and its proof target fixed."""

import json
import re
import shutil
import tempfile
from pathlib import Path

from proof_attachments import ProofAudit, digest_of, isolated_environment


FIXTURES = Path(__file__).resolve().parents[1] / "tests/installed-toolchain"
HEURISTIC = FIXTURES / "heuristic"
CASES_ROOT = FIXTURES / "library-changes"
RING = "algebra/Ring.lymx"
TARGET = "client.pick"


def publish_version(issuer, stage, source, text, export=None, *, label=None, dependencies=()):
    """Reuse the original provider path so private names cannot change just because of a move."""
    original = issuer.directory / "versions"
    path = original / source
    path.parent.mkdir(parents=True, exist_ok=True)
    path.write_text(text)
    owner = source.split("/")[0]
    inputs, pin = issuer.publish(owner, original, [source], stage, archive=stage, dependencies=selection(dependencies))
    if export:
        issuer.export(export, inputs, pin, label=label)
    shutil.rmtree(issuer.directory / "provider")
    shutil.rmtree(original)
    return tuple(issuer.libraries[-2:]), pin


def selection(libraries, flag="--library"):
    return [arg for path, digest in libraries for arg in (flag, path, digest)]


class Customer:
    """Check one fixed theorem before and after each separate replacement."""

    def __init__(self, issuer, inputs, target, declarations, label="customer"):
        self.issuer, self.inputs, self.target = issuer, inputs, target
        self.digests = {Path(path): digest_of(Path(path)) for path in inputs if Path(path).suffix in (".lym", ".lymx")}
        self.source = next(iter(self.digests))
        self.digest = self.digests[self.source]
        self.module = target.rsplit(".", 1)[0]
        self.names = {f'{self.module}.{declaration}' for declaration in declarations}
        issuer.audit.record(label, **{label + "Sha256": self.digest})
        if len(self.digests) > 1:
            issuer.audit.record(label + "Inputs", **{label + "Inputs": [
                {"file": path.name, "sha256": pin} for path, pin in self.digests.items()
            ]})

    def session(self, stage, env, initial, replacement=(), reject=None):
        audit = self.issuer.audit
        args = ["check-session", "--proof", self.target, *selection(initial),
                *selection(replacement, "--next-library"), *self.inputs]
        lines = audit.run(stage, audit.maintenance, args, self.issuer.directory, env, rejection=reject)
        report = json.loads("\n".join(lines))
        for result in report.values():
            for diagnostic in result["diagnostics"]:
                if diagnostic["span"]:
                    diagnostic["span"].pop("sourcePath", None)
        audit.record(stage, **{stage: report})
        return report

    def check_work(self, result, needed, replayed):
        # Direct theorem fixtures have one event per declaration. Effect bodies can instead
        # appear in both lists, and forward references can trigger multiple attempts.
        expected = [(name, "replay" if name in replayed else "elaborate") for name in needed]
        actual = [(e["declaration"].split("$overload")[0], e["action"]) for e in result["declarationWork"]
                  if e["module"] == self.module]
        if sorted(actual) != sorted(expected):
            raise RuntimeError(f"unexpected declaration work at {self.target}: {actual} instead of {expected}")
        return len(needed) - len(replayed), len(replayed)

    def checked(self, result, opaque, libraries, mode, replayed=()):
        work = self.check_work(result, self.names if mode == "rebuilt" else set(), replayed)
        module, = (m for m in result["moduleChecks"] if m["module"] == self.module)
        if (not result["passed"] or not module[mode] or module["artifactFallback"] is not None
                or (module["elaborationAttempts"], module["replayedProofGroups"]) != work):
            raise RuntimeError(f"unexpected {mode} work in {self.target}: {module}")
        if {p["sha256"] for p in result["trustedInterfacePublications"]} != {digest for _, digest in libraries}:
            raise RuntimeError(f"did not check the selected libraries for {self.target}")
        proof = result["proofReplay"]
        if (proof["target"] != self.target or proof["opaque"] != sorted(opaque)
                or proof["axioms"] or proof["certificates"] != 1):
            raise RuntimeError(f"unexpected replay for {self.target}: {proof}")
        return {key: result[key] for key in ("packages", "kernelRules", "trustSummary",
                                             "trustedInterfacePublications", "proofReplay")}

    def exercise(self, stage, before, after, *, initial=(), changed=None, replayed=(), rejection=None, attempted=None):
        reason = rejection[0] if rejection else None
        if len(before) != len(after) or sum(a[1] != b[1] for a, b in zip(before, after)) != 1:
            raise ValueError(f"{stage} must change exactly one library digest")
        with tempfile.TemporaryDirectory(prefix="lym-edit-") as directory:
            state = isolated_environment(Path(directory))
            edit = self.session(stage, state, before, after, reason)
            first = self.checked(edit["first"], initial, before, "rebuilt")
            if first != self.checked(edit["repeat"], initial, before, "reused"):
                raise RuntimeError(f"unstable check before {stage}")
            restore = self.session(stage + ".restore", state, after, reject=reason)
            if reason:
                original = self.session(stage + ".original", state, before)
                if first != self.checked(original["first"], initial, before, "restored"):
                    raise RuntimeError("the failed edit damaged the original selection")
        with tempfile.TemporaryDirectory(prefix="lym-clean-") as directory:
            clean = self.session(stage + ".clean", isolated_environment(Path(directory)), after, reject=reason)
        if any(digest_of(path) != digest for path, digest in self.digests.items()):
            raise RuntimeError("the customer changed across library selections")
        if reason:
            self.check_failure(stage, rejection[1], edit["replaced"], restore, clean)
            reached = self.names if attempted is None else attempted
            for report in (edit["replaced"], restore["first"]):
                self.check_work(report, reached, replayed)
            self.check_work(clean["first"], reached, ())
            return
        selected = initial if changed is None else changed
        result = self.checked(edit["replaced"], selected, after, "rebuilt", replayed)
        for report, mode in ((restore, "restored"), (clean, "rebuilt")):
            if (result != self.checked(report["first"], selected, after, mode)
                    or result != self.checked(report["repeat"], selected, after, "reused")):
                raise RuntimeError(f"session, cache and clean rebuild disagree for {stage}")
        if first["proofReplay"]["typeSha256"] != result["proofReplay"]["typeSha256"]:
            raise RuntimeError(f"the theorem changed during {stage}")
        for key in ("packages", "kernelRules", "trustSummary"):
            if first[key] != result[key]:
                raise RuntimeError(f"unexpected change to {key} during {stage}")
        return result["proofReplay"]

    def check_failure(self, stage, marker, replaced, restore, clean):
        start = self.source.read_text().index(marker)
        if "repeat" in restore or "repeat" in clean:
            raise RuntimeError(f"retried a failed check during {stage}")
        for result in (replaced, restore["first"], clean["first"]):
            if (result["passed"] or "proofReplay" in result or len(result["diagnostics"]) != 1
                    or result["diagnostics"] != replaced["diagnostics"]
                    or result["diagnostics"][0]["span"]["startOffset"] != start):
                raise RuntimeError(f"inconsistent failure at {marker} during {stage}: {result['diagnostics']}")


def publish_inputs(issuer):
    zero = "zero/Choose.lymx"
    one = "one/Choose.lymx"
    search = "search/Select.lymx"
    laws = (HEURISTIC / zero).read_text()
    strategy = (HEURISTIC / search).read_text()
    original, pin = publish_version(issuer, "initial", zero, laws, "zero.atZero")
    other, _ = publish_version(issuer, "successor", one, (HEURISTIC / one).read_text(), "one.atOne")
    normal, _ = publish_version(issuer, "strategy", search, strategy)
    no_match, _ = publish_version(issuer, "noMatch", zero, laws.replace("reflexive, atZero", "reflexive"))
    unused, _ = publish_version(issuer, "reserve", zero, laws + "\npublic rulegroup unused { atZero }\n")
    separate, _ = publish_version(issuer, "otherEntry", search, strategy.replace(
        "search([group])", "ProofPlan.sequence([ProofAction.solve(group)])"))
    # Keep both public tactic entry points unchanged. Only the private choice of which plan to try changes.
    last, _ = publish_version(issuer, "preferLast", search, strategy.replace(
        "case List.cons(first, rest) => List.cons(attempt(first), alternatives(rest))",
        """case List.cons(first, rest) => {
        val later = alternatives(rest)
        when (later) {
            case List.nil => [attempt(first)]
            case List.cons(_, _) => later
        }
    }"""))
    refuse, _ = publish_version(issuer, "refuse", search, strategy.replace(
        "ProofStep.runPlan<Bool, ProofPlan>(ProofPlan.firstPlan(alternatives(choices)), true, true)",
        'ProofStep.fail<Bool, ProofPlan>("candidate rejected by updated strategy")'))
    baseline = (original, other, normal)
    return pin, baseline, {
        "grow": ((no_match, other, normal), baseline, "one.atOne", "zero.atZero"),
        "inactive": (baseline, (unused, other, normal), "zero.atZero", "zero.atZero"),
        "inactiveTactic": (baseline, (original, other, separate), "zero.atZero", "zero.atZero"),
        "strategyEdit": (baseline, (original, other, last), "zero.atZero", "one.atOne"),
        "reject": (baseline, (original, other, refuse), "zero.atZero", None),
    }


def replacement_case(checker, record, *, profile=False):
    with tempfile.TemporaryDirectory(prefix="lym-evidence-") as temporary:
        audit = ProofAudit(checker, record, Path(temporary), profile=profile)
        with audit.issue() as issuer:
            pin, baseline, edits = publish_inputs(issuer)
            client = issuer.sources(HEURISTIC, "client", ["client/Pick.lymx"])
            customer = Customer(issuer, client, TARGET, ["unchanged", "pick"])
            issuer.export(TARGET, [*selection(baseline), *client])
            for stage, (before, after, first, last) in edits.items():
                if last:
                    replayed = customer.names if stage in ("inactive", "inactiveTactic") else ["client.unchanged"]
                    customer.exercise(stage, before, after, initial=[first], changed=[last], replayed=replayed)
                else:
                    customer.exercise(stage, before, after, initial=[first], replayed=["client.unchanged"],
                                      rejection=(["candidate rejected by updated strategy"], "@useBoth"))
        # Even a new strategy that fails cannot invalidate the original, separately issued proof.
        audit.verify("clientOnly", TARGET, pending={"zero.atZero": pin})
        audit.reject("unselected", TARGET, ["one.atOne"], "unrelated proof for 'one.atOne'")
        audit.verify("completeEvidence", TARGET, ["zero.atZero"], verified=["zero.atZero"])


def ring_reads_case(checker, record, *, profile=False):
    """Keep the hand-written certificate in the same module as the six strategy proofs."""
    root = FIXTURES / "polynomial"
    source = "strategy/Ring.lymx"
    strategy = (root / source).read_text()
    extra = strategy + "\n@tactic public fun spare(): ProofPlan = ProofPlan.sequence([ProofAction.refl])\n"
    laws = ("algebra.agree", "algebra.normalizedAdd", "algebra.normalizedMul")
    shared = ("algebra.orderedSumSound", "algebra.evaluateSum", "algebra.evaluateExpansion")
    with tempfile.TemporaryDirectory(prefix="lym-evidence-") as directory:
        audit = ProofAudit(checker, record, Path(directory), profile=profile)
        with audit.issue() as issuer:
            inputs, pin = issuer.publish("algebra", root, [
                RING, "algebra/SortedFold.lymx", "algebra/Polynomial.lymx", "algebra/Certificates.lymx",
            ])
            algebra = tuple(issuer.libraries[-2:])
            for law in laws:
                issuer.export(law, inputs, pin)
            shutil.rmtree(issuer.directory / "provider")
            original, _ = publish_version(issuer, "initial", source, strategy)
            spare, _ = publish_version(issuer, "spare", source, extra)
            shorter, _ = publish_version(issuer, "shorter", source, strategy.replace("normalize(16,", "normalize(12,"))
            empty, _ = publish_version(issuer, "empty", source, strategy.replace("normalize(16,", "normalize(0,"))
            client = issuer.sources(root, "client", ["client/Basic.lymx", "client/Checked.lymx"])
            customer = Customer(issuer, client, "client.automatedSquare", [
                "addZeroRight", "mulOneRight", "mulZeroRight", "commute", "automatedSquare", "distribute", "checkedSquare",
            ])
            before = [algebra, original]
            issuer.export(customer.target, [*selection(before), *client])
            customer.exercise("unused", before, [algebra, spare], initial=laws, replayed=customer.names)
            customer.exercise("depth", before, [algebra, shorter], initial=laws, replayed=["client.checkedSquare"])
            customer.exercise("exhausted", before, [algebra, empty], initial=laws,
                              rejection=(["ring: expression depth exceeded"], "@ring"), attempted=["client.addZeroRight"])
        audit.verify("clientOnly", customer.target, pending=dict.fromkeys(laws, pin))
        audit.verify("completeEvidence", customer.target, laws, verified=[*laws, *shared])


def plan_reads_case(checker, record, *, profile=False):
    """Implicit and explicit choices share one strategy. Its tail is read only when reached."""
    source = "plans/Choose.lymx"
    text = (CASES_ROOT / source).read_text()
    off = text.replace("Switch(true)", "Switch(false)")
    changed = "fallback(n: Nat)"
    direct, fallback = "plans.direct", "plans.fallback"
    with tempfile.TemporaryDirectory(prefix="lym-evidence-") as directory:
        audit = ProofAudit(checker, record, Path(directory), profile=profile)
        with audit.issue() as issuer:
            original, pin = publish_version(issuer, "initial", source, text, direct)
            other, other_pin = publish_version(issuer, "other", source, off, fallback)
            ignored, _ = publish_version(issuer, "ignored", source, text.replace(changed, "fallback(n: Bool)"))
            wrong, _ = publish_version(issuer, "wrong", source, off.replace(changed, "fallback(n: Bool)"))
            client = issuer.sources(CASES_ROOT, "client", ["client/Local.lymx"])
            customer = Customer(issuer, client, "client.configured", ["ordinary", "explicit", "configured"])
            issuer.export(customer.target, [*selection([original]), *client])
            updated = ["--module", "client", *selection([other]), *client]
            updated_pin = issuer.publish_inputs("updated", updated, "updated")
            if updated_pin == audit.files[customer.target]["publication"]:
                raise RuntimeError("changing the default setting did not change the customer publication")
            issuer.export(customer.target, updated, updated_pin, label="alternate")
            stable = ["client.ordinary", "client.explicit"]
            customer.exercise("unusedTail", [original], [ignored], initial=[direct], replayed=customer.names)
            customer.exercise("setting", [original], [other], initial=[direct], changed=[fallback], replayed=stable)
            customer.exercise("reachedTail", [other], [wrong], initial=[fallback], replayed=stable,
                              rejection=(["does not match"], "@apply(fallback) }\n        }"))
        audit.verify("clientOnly", customer.target, pending={direct: pin})
        audit.verify("alternateOnly", "alternate", pending={fallback: other_pin})
        audit.verify("completeEvidence", customer.target, [direct], verified=[direct])
        audit.verify("alternateComplete", "alternate", [fallback], verified=[fallback])


def family_case(checker, record, *, profile=False):
    """Keep the selected family and its companion in one checked mutual block."""
    root = FIXTURES / "formalization/provider"
    source, tactic = "paths/Types.lymx", "companions/Induct.lymx"
    shapes = (root / source).read_text() + "\npublic fun origin(): Left<0> #transparent = Left.zero\n"
    with tempfile.TemporaryDirectory(prefix="lym-evidence-") as directory:
        audit = ProofAudit(checker, record, Path(directory), profile=profile)
        with audit.issue() as issuer:
            plans, _ = publish_version(issuer, "strategy", tactic, (root / tactic).read_text())
            types, _ = publish_version(issuer, "initial", source, shapes)
            extra, _ = publish_version(issuer, "extra", source, shapes + "\npublic inductive class Other(value: Nat): Type")
            peer, _ = publish_version(issuer, "peer", source, shapes.replace("tail: Left<k>", "tail: Left<k>, mark: Nat"))
            closed, _ = publish_version(issuer, "private", source, shapes.replace("case next", "private case next"))
            client = issuer.sources(CASES_ROOT, "client", ["client/Paths.lymx"])
            customer = Customer(issuer, client, "client.atZero", ["unchanged", "same", "atZero"])
            issuer.export(customer.target, [*selection([types, plans]), *client])
            customer.exercise("unrelated", [types, plans], [extra, plans], replayed=customer.names)
            customer.exercise("companion", [types, plans], [peer, plans], replayed=["client.unchanged"])
            customer.exercise("hidden", [types, plans], [closed, plans], replayed=["client.unchanged"],
                              rejection=(["inaccessible eliminator"], "@selectCases"))
        audit.verify("completeEvidence", customer.target)


def branch_reads_case(checker, record, *, profile=False):
    """Keep the original mixed tree customer, including its hand-written companion annotations."""
    project = FIXTURES / "formalization"
    source, tactic = "shapes/Tree.lymx", "companions/Induct.lymx"
    shapes = (project / "provider" / source).read_text()
    plans = (project / "provider" / tactic).read_text()
    entry = "simplify(subject, [first, second])"
    law = "shapes.joinEquation"
    with tempfile.TemporaryDirectory(prefix="lym-evidence-") as directory:
        audit = ProofAudit(checker, record, Path(directory), profile=profile)
        with audit.issue() as issuer:
            types, pin = publish_version(issuer, "initial", source, shapes, law)
            extra, _ = publish_version(issuer, "extra", source, shapes + "\npublic inductive class Other(value: Bool): Type")
            closed, _ = publish_version(issuer, "private", source, shapes.replace("case stop:", "private case stop:"))
            base, _ = publish_version(issuer, "strategy", tactic, plans)
            changed, _ = publish_version(issuer, "edited", tactic, plans.replace(entry, f"ProofPlan.sequencePlans([{entry}])"))
            wrong, _ = publish_version(issuer, "reversed", tactic, plans.replace(entry, "simplify(subject, [second, first])"))
            client = issuer.sources(project / "client", "client", ["branching/Shapes.lymx"])
            customer = Customer(issuer, client, "branching.rebuilt", ["rebuilt", "planned", "pick", "children", "higher"])
            before = [types, base]
            issuer.export(customer.target, [*selection(before), *client])
            reusable = customer.names - {"branching.pick"}
            customer.exercise("unrelated", before, [extra, base], initial=[law], replayed=reusable)
            customer.exercise("strategyEdit", before, [types, changed], initial=[law], replayed=reusable - {"branching.planned"})
            customer.exercise("swapped", before, [types, wrong], initial=[law], replayed=[customer.target],
                              rejection=(["invalid companion motive for 'lym.core.List'"], "@simplifyBoth"),
                              attempted=[customer.target, "branching.planned"])
            customer.exercise("hidden", before, [closed, base], initial=[law],
                              rejection=(["inaccessible eliminator 'shapes.Tree.nestedRec'"], "@induct"),
                              attempted=[customer.target])
        audit.verify("clientOnly", customer.target, pending={law: pin})
        audit.verify("completeEvidence", customer.target, [law], verified=[law])


def solve_case(checker, record, *, profile=False):
    zero, one = "zero/Choose.lymx", "one/Choose.lymx"
    text = (HEURISTIC / zero).read_text()
    old = "public theorem reflexive<A: Type u>(x: A): x == x by proof { @exact(refl) }"
    new = """public theorem reflexive(P: Nat -> Prop, given: P(1)): Exists<Nat, P> by proof {
    @exact(Exists(1, given))
}"""
    earlier = text.replace(old, new)
    with tempfile.TemporaryDirectory(prefix="lym-evidence-") as directory:
        audit = ProofAudit(checker, record, Path(directory), profile=profile)
        with audit.issue() as issuer:
            a, pin = publish_version(issuer, "initial", zero, text, "zero.atZero")
            b, _ = publish_version(issuer, "successor", one, (HEURISTIC / one).read_text(), "one.atOne")
            unused, _ = publish_version(issuer, "reserve", zero, text + "\npublic rulegroup idle { atZero }\n")
            first, _ = publish_version(issuer, "earlier", zero, earlier)
            reverse, _ = publish_version(issuer, "reverse", zero, earlier.replace("reflexive, atZero", "atZero, reflexive"))
            empty, _ = publish_version(issuer, "noMatch", zero, text.replace("reflexive, atZero", "reflexive"))
            client = issuer.sources(HEURISTIC, "client", ["client/Solve.lymx"])
            customer = Customer(issuer, client, TARGET, ["unchanged", "second", "pick"])
            issuer.export(TARGET, [*selection([a, b]), *client])
            customer.exercise("inactive", [a, b], [unused, b], initial=["zero.atZero"], replayed=customer.names)
            for stage, before, after, original, changed in [
                ("signature", a, first, "zero.atZero", "zero.reflexive"),
                ("order", first, reverse, "zero.reflexive", "zero.atZero"),
                ("leave", a, empty, "zero.atZero", "one.atOne"),
                ("grow", empty, a, "one.atOne", "zero.atZero"),
            ]:
                customer.exercise(stage, [before, b], [after, b], initial=[original], changed=[changed],
                                  replayed=["client.unchanged", "client.second"])
        audit.verify("clientOnly", TARGET, pending={"zero.atZero": pin})
        audit.reject("unselected", TARGET, ["one.atOne"], "unrelated proof for 'one.atOne'")
        audit.verify("completeEvidence", TARGET, ["zero.atZero"], verified=["zero.atZero"])


def rewrite_case(checker, record, *, profile=False):
    source, target = "laws/Keep.lymx", "client.reduced"
    text = (CASES_ROOT / source).read_text()
    helper = "public import lym.logic.iffRefl"
    with tempfile.TemporaryDirectory(prefix="lym-evidence-") as directory:
        audit = ProofAudit(checker, record, Path(directory), profile=profile)
        with audit.issue() as issuer:
            original, pin = publish_version(issuer, "initial", source, text)
            inputs = issuer.sources(CASES_ROOT, "client", ["client/Keep.lymx"])
            customer = Customer(issuer, inputs, target, ["reduced", "forwards", "backwards", "reflexive"])
            issuer.export(target, [*selection([original]), *inputs])
            names = None
            for stage, version, recheck, selected in [
                ("inactive", text + "\npublic rulegroup idle { last }\n", set(), "laws.first"),
                ("order", text.replace("first, last", "last, first"), {target}, "laws.last"),
                ("alias", text.replace(helper, helper + " as renamed"), set(), "laws.first"),
                ("hidden", text.replace(helper, ""), {"client.reflexive"}, None),
            ]:
                replacement, _ = publish_version(issuer, stage + "Library", source, version)
                reject = None if selected else (["requires checked logical support 'lym.logic.iffRefl'"], "@simp()")
                proof = customer.exercise(stage, [original], [replacement], initial=["laws.first"], changed=[selected],
                                          replayed=customer.names - recheck, rejection=reject)
                if proof and names is None:
                    names = re.findall(r"laws\.\w+\$overload[0-9a-f]{64}", proof["type"])
                    if [name.split("$")[0] for name in names] != ["laws.keep", "laws.other"]:
                        raise RuntimeError(f"missing opaque functions in rewritten type: {proof}")
            # The source proof uses both equations. A rejected export must leave the customer intact.
            path, digest = audit.proofs[target]
            local = issuer.sources(CASES_ROOT, "original", [source])
            audit.run("sealed", audit.maintenance, [
                "export-proof", "laws.first", "--publication", pin, "--output", path, "--module", "laws", *local,
            ], issuer.directory, issuer.environment, rejection=[
                "cannot export 'laws.first' against the published interface", "signature-only definitions", *names,
            ])
            if digest_of(Path(path)) != digest:
                raise RuntimeError("unreplayable proof replaced the existing attachment")
            audit.record("sealed", rejectedSignatureOnlyExport=True)
            # Revealing the equations creates a different publication. Reissue the same customer's proof.
            opened, new_pin = publish_version(issuer, "equations", source,
                                              text.replace(": Nat = n", ": Nat #transparent = n"), "laws.first")
            updated = ["--module", "client", *selection([opened]), *inputs]
            new_customer = issuer.publish_inputs("updated", updated, "updated")
            if new_pin == pin or new_customer == audit.files[target]["publication"] or digest_of(customer.source) != customer.digest:
                raise RuntimeError("both publications must change while the customer source stays fixed")
            issuer.export(target, updated, new_customer, label="reissued")
        audit.verify("clientOnly", target, pending={"laws.first": pin}, definitions=names)
        audit.reject("differentVisibility", target, ["laws.first"], "mismatched publication")
        audit.verify("completeEvidence", "reissued", ["laws.first"], verified=["laws.first"])


def equation_case(checker, record, *, profile=False):
    root, source = CASES_ROOT, "operators/Image.lymx"
    name, target = "operators.self", "client.evaluates"
    text = (root / source).read_text()
    with tempfile.TemporaryDirectory(prefix="lym-evidence-") as directory:
        audit = ProofAudit(checker, record, Path(directory), profile=profile)
        with audit.issue() as issuer:
            original, pin = publish_version(issuer, "initial", source, text, name)
            client = issuer.sources(root, "client", ["client/Image.lymx"])
            customer = Customer(issuer, client, target, ["untouched", "sameCall", "evaluates"])
            issuer.export(target, [*selection([original]), *client])
            for stage, version, replayed in [
                ("unread", text + "\npublic fun other(x: Bool): Bool #transparent = x\n", customer.names),
                ("overload", text + "\npublic fun image(x: Bool): Bool #transparent = x\n", ["client.untouched"]),
                ("rewrite", text.replace("= n\n", "= if (true) n else 0\n"), ["client.untouched", "client.sameCall"]),
                ("different", text.replace("= n\n", "= 0\n"), ["client.untouched", "client.sameCall"]),
                ("opaque", text.replace(" #transparent", ""), ["client.untouched"]),
            ]:
                other = stage == "overload"
                replacement, identity = publish_version(issuer, stage + "Library", source, version,
                                                         name if other else None, label="other.self" if other else None)
                if pin == identity:
                    raise RuntimeError(f"{stage} did not change the publication")
                reject = (["type mismatch"], "public theorem evaluates") if stage in ("different", "opaque") else None
                proof = customer.exercise(stage, [original], [replacement], initial=[name], replayed=replayed, rejection=reject)
                if proof and "operators.image$overload" not in proof["type"]:
                    raise RuntimeError("expected the selected declaration identity in the theorem")
        audit.verify("clientOnly", target, pending={name: pin})
        audit.reject("sameName", target, ["other.self"], "mismatched publication")
        audit.verify("completeEvidence", target, [name], verified=[name])


def structure_customer(issuer, filename, *others):
    inputs = issuer.sources(CASES_ROOT, "customer-" + filename, [f"client/{filename}.lymx"])
    return Customer(issuer, inputs, "client." + filename.lower(), [*others, filename.lower()], filename)


def parent_case(checker, record, *, profile=False):
    """The same fields and field types can have different implicit parent paths."""
    ring = (FIXTURES / "polynomial" / RING).read_text()
    both = ring.replace(": Monoid<A> as addition {\n    context val multiplication: Monoid<A>",
                        ": Monoid<A> as addition, Monoid<A> as multiplication {")
    # Keep the exported conversion consistent with the new index of the inverse laws.
    changed = ring.replace("Inverses<A, semiring.addition> as additive",
                           "Inverses<A, semiring.multiplication> as additive").replace(
        "AddGroup.mk<A>(r.semiring.addition,", "AddGroup.mk<A>(r.semiring.multiplication,")
    unit = "algebra.unitLaw"
    with tempfile.TemporaryDirectory(prefix="lym-evidence-") as directory:
        audit = ProofAudit(checker, record, Path(directory), profile=profile)
        with audit.issue() as issuer:
            original, pin = publish_version(issuer, "initial", RING, ring, unit)
            spare, _ = publish_version(issuer, "spare", RING, ring + "\npublic inductive class Spare(flag: Bool): Type")
            extra, _ = publish_version(issuer, "twoParents", RING, both)
            product, _ = publish_version(issuer, "product", RING, changed)
            customer = structure_customer(issuer, "Choose", "untouched")
            issuer.export(customer.target, [*selection([original]), *customer.inputs])
            customer.exercise("unrelated", [original], [spare], initial=[unit], replayed=customer.names)
            customer.exercise("ambiguous", [original], [extra], initial=[unit], replayed=["client.untouched"],
                              rejection=(["ambiguous lexical context", "r.semiring.addition", "r.semiring.multiplication"],
                                         "withUnit(x)"))
            structure_customer(issuer, "Explicit").exercise("specified", [original], [extra], initial=[unit],
                                                           replayed=["client.explicit"])
            structure_customer(issuer, "Rebuild").exercise("conflict", [original], [product], rejection=(
                ["shared record conflict", "Ring.semiring.multiplication.op", "Ring.additive.base.op"], "p).semiring"))
        audit.verify("clientOnly", customer.target, pending={unit: pin})
        audit.verify("completeEvidence", customer.target, [unit], verified=[unit])


def premise_case(checker, record, *, profile=False):
    """Keep the subgroup evidence as a field but stop making it an automatic parent."""
    group, source = "subgroup/Subgroup.lymx", "evidence/Closed.lymx"
    law = (CASES_ROOT / source).read_text()
    field = law.replace(": Subgroup<A, g, H> as law {}", " { context val law: Subgroup<A, g, H> }")
    unit, ext = "algebra.unitLaw", "subgroup.memberExt"
    with tempfile.TemporaryDirectory(prefix="lym-evidence-") as directory:
        audit = ProofAudit(checker, record, Path(directory), profile=profile)
        with audit.issue() as issuer:
            ring, ring_pin = publish_version(issuer, "algebra", RING, (FIXTURES / "polynomial" / RING).read_text(), unit)
            subgroup, subgroup_pin = publish_version(issuer, "subgroup", group,
                (FIXTURES / "structures" / group).read_text(), ext, dependencies=[ring])
            shared = [ring, subgroup]
            original, _ = publish_version(issuer, "parent", source, law, dependencies=shared)
            extra = law + "\npublic theorem spare(u: Nat): u == u by proof { @exact(refl) }"
            spare, _ = publish_version(issuer, "spare", source, extra, dependencies=shared)
            changed, _ = publish_version(issuer, "field", source, field, dependencies=shared)
            before, after = [*shared, original], [*shared, changed]
            customer = structure_customer(issuer, "Restricted")
            issuer.export(customer.target, [*selection(before), *customer.inputs])
            customer.exercise("unrelated", before, [*shared, spare], initial=[unit, ext], replayed=customer.names)
            customer.exercise("withdraw", before, after, initial=[unit, ext], rejection=(
                ["missing lexical context", "algebra.groupAddition -> subgroup.subgroupGroup ->", "subgroup.Subgroup"],
                "withUnit(x)"))
            structure_customer(issuer, "Stated").exercise("stated", before, after, initial=[unit, ext],
                                                         replayed=["client.stated"])
        paths = audit.verify("clientOnly", customer.target, pending={unit: ring_pin, ext: subgroup_pin})
        via_builder, = (path for path in paths if path.endswith(" -> " + ext))
        if not via_builder.startswith(f"dependency {customer.target} -> subgroup.subgroupGroup$overload"):
            raise RuntimeError(f"missing the selected subgroup builder on the path to {ext}")
        audit.verify("additionOnly", customer.target, [unit], verified=[unit], pending={ext: subgroup_pin},
                     paths=[via_builder])
        audit.verify("completeEvidence", customer.target, [unit, ext], verified=[unit, ext])
