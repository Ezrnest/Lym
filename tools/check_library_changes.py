"""Change one published dependency while keeping the customer and its proof target fixed."""

import json
import shutil
import tempfile
from pathlib import Path

from proof_attachments import ProofAudit, digest_of, isolated_environment


ROOT = Path(__file__).resolve().parents[1] / "tests/installed-toolchain/heuristic"
TARGET = "client.pick"


def publish_version(issuer, stage, source, text, export=None):
    """Reuse the original provider path so private names cannot change just because of a move."""
    original = issuer.directory / "versions"
    path = original / source
    path.parent.mkdir(parents=True, exist_ok=True)
    path.write_text(text)
    owner = source.split("/")[0]
    inputs, pin = issuer.publish(owner, original, [source], stage, archive=stage)
    if export:
        issuer.export(export, inputs, pin)
    shutil.rmtree(issuer.directory / "provider")
    shutil.rmtree(original)
    return tuple(issuer.libraries[-2:]), pin


def selection(libraries, flag="--library"):
    return [arg for path, digest in libraries for arg in (flag, path, digest)]


def session(issuer, client, stage, env, initial, replacement=(), reject=None):
    audit = issuer.audit
    args = ["check-session", "--proof", TARGET, *selection(initial), *selection(replacement, "--next-library"), *client]
    report = json.loads("\n".join(audit.run(stage, audit.maintenance, args, issuer.directory, env, rejection=reject)))
    for result in report.values():
        for diagnostic in result["diagnostics"]:
            if diagnostic["span"]:
                diagnostic["span"].pop("sourcePath", None)
    audit.record(stage, **{stage: report})
    return report


def publish_inputs(issuer):
    zero = "zero/Choose.lymx"
    one = "one/Choose.lymx"
    search = "search/Select.lymx"
    laws = (ROOT / zero).read_text()
    strategy = (ROOT / search).read_text()
    original, pin = publish_version(issuer, "initial", zero, laws, "zero.atZero")
    other, _ = publish_version(issuer, "successor", one, (ROOT / one).read_text(), "one.atOne")
    normal, _ = publish_version(issuer, "strategy", search, strategy)
    no_match, _ = publish_version(issuer, "noMatch", zero, laws.replace("reflexive, atZero", "reflexive"))
    unused, _ = publish_version(issuer, "reserve", zero, laws + "\npublic rulegroup unused { atZero }\n")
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
        "strategyEdit": (baseline, (original, other, last), "zero.atZero", "one.atOne"),
        "reject": (baseline, (original, other, refuse), "zero.atZero", None),
    }


def compare_result(result, rule, libraries, mode, attempts, groups):
    if rule is None:
        if result["passed"] or "proofReplay" in result or len(result["diagnostics"]) != 1:
            raise RuntimeError(f"expected a failed attempt with no replayed theorem: {result}")
        return result["diagnostics"]
    work, = (m for m in result["moduleChecks"] if m["module"] == "client")
    if (not result["passed"] or not work[mode] or work["artifactFallback"] is not None
            or work["elaborationAttempts"] != attempts or work["replayedProofGroups"] != groups):
        raise RuntimeError(f"unexpected {mode} work in {rule}: {work}")
    if {p["sha256"] for p in result["trustedInterfacePublications"]} != {digest for _, digest in libraries}:
        raise RuntimeError(f"did not check the selected libraries for {rule}")
    proof = result["proofReplay"]
    if proof["target"] != TARGET or proof["opaque"] != [rule] or proof["axioms"] or proof["certificates"] != 1:
        raise RuntimeError(f"unexpected replay for {rule}: {proof}")
    return {key: result[key] for key in ("packages", "kernelRules", "trustSummary",
                                         "trustedInterfacePublications", "proofReplay")}


def exercise(issuer, client, stage, before, after, first_rule, next_rule):
    reason = None if next_rule else ["candidate rejected by updated strategy"]
    with tempfile.TemporaryDirectory(prefix="lym-edit-") as directory:
        state = isolated_environment(Path(directory))
        edit = session(issuer, client, stage, state, before, after, reason)
        # Another process must restore the changed proof, or fail again at the same source span.
        restore = session(issuer, client, stage + ".restore", state, after, reject=reason)
        if reason:
            original = session(issuer, client, stage + ".original", state, before)
            if (compare_result(original["first"], first_rule, before, "restored", 0, 0)
                    != compare_result(edit["first"], first_rule, before, "rebuilt", 2, 0)):
                raise RuntimeError("the failed edit damaged the original selection")
    with tempfile.TemporaryDirectory(prefix="lym-clean-") as directory:
        clean = session(issuer, client, stage + ".clean", isolated_environment(Path(directory)), after, reject=reason)

    first = compare_result(edit["first"], first_rule, before, "rebuilt", 2, 0)
    if first != compare_result(edit["repeat"], first_rule, before, "reused", 0, 0):
        raise RuntimeError(f"unstable check before {stage}")
    # The unrelated direct proof remains eligible for checked group replay. The tactic is rerun.
    changed = compare_result(edit["replaced"], next_rule, after, "rebuilt", 1, 1)
    if (changed != compare_result(restore["first"], next_rule, after, "restored", 0, 0)
            or changed != compare_result(clean["first"], next_rule, after, "rebuilt", 2, 0)):
        raise RuntimeError(f"session, cache and clean rebuild disagree for {stage}")
    if reason:
        start = Path(client[-1]).read_text().index("@useBoth")
        if changed[0]["span"]["startOffset"] != start or "repeat" in restore or "repeat" in clean:
            raise RuntimeError(f"failure was not localized to the updated strategy: {changed}")
    else:
        for report in (restore, clean):
            if changed != compare_result(report["repeat"], next_rule, after, "reused", 0, 0):
                raise RuntimeError(f"unstable repeated check after {stage}")
        if first["proofReplay"]["typeSha256"] != changed["proofReplay"]["typeSha256"]:
            raise RuntimeError(f"the theorem changed during {stage}")
        for key in ("packages", "kernelRules", "trustSummary"):
            if first[key] != changed[key]:
                raise RuntimeError(f"unexpected change to {key} during {stage}")


def replacement_case(checker, record, *, profile=False):
    with tempfile.TemporaryDirectory(prefix="lym-evidence-") as temporary:
        audit = ProofAudit(checker, record, Path(temporary), profile=profile)
        with audit.issue() as issuer:
            pin, baseline, edits = publish_inputs(issuer)
            client = issuer.sources(ROOT, "client", ["client/Pick.lymx"])
            source = Path(client[-1])
            digest = digest_of(source)
            issuer.export(TARGET, [*selection(baseline), *client])
            for stage, edit in edits.items():
                exercise(issuer, client, stage, *edit)
                if digest_of(source) != digest:
                    raise RuntimeError("the customer changed across library selections")
            audit.record("changes", customerSha256=digest)
        # Even a new strategy that fails cannot invalidate the original, separately issued proof.
        audit.verify("clientOnly", TARGET, pending={"zero.atZero": pin})
        audit.reject("unselected", TARGET, ["one.atOne"], "unrelated proof for 'one.atOne'")
        audit.verify("completeEvidence", TARGET, ["zero.atZero"], verified=["zero.atZero"])
