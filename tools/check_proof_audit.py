"""Check installed proof receipts and replay the evidence without any generation inputs."""

import argparse
import json
import os
import re
import shutil
import tempfile
from concurrent.futures import ThreadPoolExecutor, as_completed
from pathlib import Path
from threading import Lock

from proof_attachments import ProofAudit, names
from check_installed_toolchain import check_rejections
from check_library_changes import (
    branch_reads_case, equation_case, family_case, parent_case, plan_reads_case, premise_case, replacement_case, rewrite_case,
    ring_reads_case, solve_case,
)
from check_structure_proofs import category_case, context_case, subgroup_case, unit_rules_case
from check_tactic_traces import (check_conversation, check_dependent, check_frames, check_grid, check_grouped, check_images,
                                 check_indexed, check_levels,
                                 check_polynomial, check_repeated, check_retry,
                                 check_schedule, check_search, check_shapes, check_simplification, check_transfers)


TESTS = Path(__file__).resolve().parents[1] / "tests"
PROOFS = TESTS / "fixtures/proofs"
FORMALIZATION = PROOFS / "formalization"
HEURISTIC = PROOFS / "heuristic"
SIMPLIFICATION = PROOFS / "simplification"
INDEXED = PROOFS / "indexed"
LEVELS = PROOFS / "levels"
RECURSION = PROOFS / "recursion"
POLYNOMIAL = PROOFS / "polynomial"
PRIVATE_PROOFS = PROOFS / "private-proofs"
FINITE = PROOFS / "finite"
PACKAGES = TESTS / "fixtures/language/packages"
WORKERS = TESTS.parent / "examples/program-contracts/user-proofs"
IMPLEMENTATIONS = PROOFS / "worker-evidence"
TOTAL_CALLS = PROOFS / "total-calls"


def check_case(checker, record, module, sources, client, theorem, target, *, controls=(), check_mismatch=False,
               provider_root=FORMALIZATION / "provider", client_root=FORMALIZATION / "client",
               provider_control=None, theorem_axiom="", variants=(), independent=(), inspect_client=None,
               additional_proofs=(), independent_root=None, rejections=(), profile=False):
    package = {theorem_axiom} if theorem_axiom else set()
    with tempfile.TemporaryDirectory(prefix="lym-evidence-") as temporary:
        audit = ProofAudit(checker, record, Path(temporary), profile=profile)
        supplements = {}
        with audit.issue() as issuer:
            # Independent packages cannot import each other, even implicitly through a shared source root.
            for other, source, *proofs in independent:
                inputs, identity = issuer.publish(other, independent_root or provider_root, [source], f"publish_{other}")
                for name in proofs:
                    issuer.export(name, inputs, identity)
                    supplements[name] = identity
                shutil.rmtree(issuer.directory / "provider")
            provider, publication = issuer.publish(module, provider_root, sources)
            included = dict(additional_proofs)
            for name in [theorem, *included]:
                issuer.export(name, provider, publication)
                supplements[name] = publication
            if provider_control:
                issuer.export(provider_control, provider, publication)
            if check_mismatch:
                issuer.reject_wrong_publication(theorem, provider)
            shutil.rmtree(issuer.directory / "provider")
            clients = [client] if isinstance(client, str) else client
            inputs = issuer.sources(client_root, "client", clients, issuer.libraries)
            if rejections:
                check_rejections(checker, inputs, issuer.directory, issuer.environment, audit.elapsed, rejections)
            if inspect_client:
                inspect_client(checker, inputs, issuer.directory, issuer.environment, record)
            for _, name in [("", target), *variants, *controls]:
                issuer.export(name, inputs)

        if provider_control:
            audit.verify("computation", provider_control, package=package)
        for stage, name in [("", target), *variants]:
            audit.verify(f"{stage}Only" if stage else "clientOnly", name, pending=supplements,
                         package=package, claims={theorem: package} if package else {},
                         paths=[f"dependency {name} -> {theorem}"] if package else None)
            additions, verified = [], set()
            for dependency in supplements:
                additions.append(dependency)
                verified.add(dependency)
                verified.update(included.get(dependency, ()))
                pending = {key: value for key, value in supplements.items() if key not in verified}
                if pending:
                    audit.verify(f"{stage}After_{dependency}", name, additions, pending=pending, verified=verified)
            audit.verify(f"{stage}WithProvider" if stage else "withProvider", name, additions,
                         verified=verified, actual=package, package=package,
                         paths=[f"dependency {name} -> {theorem} -> {theorem_axiom}"] if package else None)
        for stage, name in controls:
            audit.verify(stage, name, package=package)


def materials_case(checker, record, *, profile=False):
    """Issue a three-module chain with a disconnected branch in each of two releases."""
    project = PROOFS / "proof-materials"
    goal, late, early, leaf = "customer.commute", "second.shifted", "first.invert", "basis.flip"
    with tempfile.TemporaryDirectory(prefix="lym-evidence-") as directory:
        audit = ProofAudit(checker, record, Path(directory), profile=profile)
        with audit.issue() as issuer:
            origin = issuer.sources(project, "origin", ["basis/Flip.lymx", "spare/Other.lymx"])
            base = issuer.publish_inputs("base", origin, "publish_base")
            issuer.export(leaf, origin, base)
            shutil.rmtree(issuer.directory / "origin")
            bundle = issuer.sources(project, "bundle", [
                "first/Invert.lymx", "second/Shift.lymx", "extra/Discard.lymx",
            ], issuer.libraries)
            edition = issuer.publish_inputs("stages", bundle)
            for name in (early, late):
                issuer.export(name, bundle, edition)
            originals = {pin: (issuer.directory / f"{name}.lymlib").stat().st_size
                         for name, pin in [("base", base), ("stages", edition)]}
            customer = issuer.sources(project, "client", ["customer/Result.lymx"], issuer.libraries)
            issuer.export(goal, customer)
            owner = audit.files[goal]["publication"]
            # Only change the discarded module. The selected bytes stay the same but the pin changes.
            with Path(bundle[-1]).open("a", encoding="utf-8") as changed:
                changed.write("\npublic theorem more(x: Nat): x == x by proof { @exact(refl) }\n")
            replacement = issuer.publish_inputs("changed", bundle, "publish_other")
            if edition == replacement:
                raise RuntimeError("an edit to an unselected module must change the original publication")
            issuer.export(early, bundle, replacement, label="otherEdition")

        def materials(stage, name, modules):
            command = audit.command(name, [], False) + ["--materials"]
            lines = audit.run(stage, audit.maintenance, command, audit.receiver, audit.environment)
            rows = {}
            for line in lines:
                if not line.startswith("interface "):
                    continue
                fields = re.fullmatch(r"interface publication=([0-9a-f]{64}) sha256=([0-9a-f]{64}) bytes=(\d+) "
                                      r"modules=\[([^]]+)\] packages=\[([^]]+)\]", line)
                if not fields:
                    raise RuntimeError(f"invalid proof interface summary: {line}")
                pin, digest, size, selected, packages = fields.groups()
                if pin in rows or selected != modules.get(pin) or selected != packages:
                    raise RuntimeError(f"incorrect proof selection: {line}")
                rows[pin] = {"sha256": digest, "bytes": int(size), "modules": selected.split(", ")}
            if rows.keys() != modules.keys():
                raise RuntimeError(f"missing proof interface records: {rows}")
            audit.record(stage, **{stage: rows})
            return rows

        client = materials("clientMaterials", goal, {owner: "customer", edition: "first, second", base: "basis"})
        provider = materials("providerMaterials", early, {edition: "first", base: "basis"})
        second = materials("secondMaterials", late, {edition: "first, second", base: "basis"})
        changed = materials("otherMaterials", "otherEdition", {replacement: "first", base: "basis"})
        if (client[base] != provider[base] or provider[edition] != changed[replacement]
                or not provider[edition]["bytes"] < second[edition]["bytes"] < client[edition]["bytes"] < originals[edition]
                or client[base]["bytes"] >= originals[base]):
            raise RuntimeError("incorrect projection of pinned library modules")
        audit.record("selection", originalBytes=originals)
        declarations = {(owner, "customer"): (1, [goal]), (edition, "second"): (2, [late]),
                        (edition, "first"): (1, []), (base, "basis"): (1, [])}
        audit.verify("clientOnly", goal, pending={late: edition}, declarations=declarations)
        declarations[edition, "first"] = (1, [early])
        audit.verify("outer", goal, [late], pending={early: edition}, verified=[late], declarations=declarations)
        declarations[base, "basis"] = (1, [leaf])
        audit.verify("inner", goal, [late, early], pending={leaf: base}, verified=[late, early], declarations=declarations)
        audit.reject("sameLogic", goal, [late, "otherEdition", leaf], "mismatched publication")
        audit.verify("completeEvidence", goal, [early, leaf, late], verified=[late, early, leaf], declarations=declarations)


def imported_family_case(checker, record, *, profile=False):
    """Reaching a public family needs every constructor type, even inside a worker."""
    project = PROOFS / "proof-materials"
    axiom, law = "lym.logic.extensionality.propExt", "laws.exchange"
    chosen, prepared, plain, assigned = "gate.chosen", "gate.prepared", "gate.plain", "gate.assigned"
    with tempfile.TemporaryDirectory(prefix="lym-evidence-") as directory:
        audit = ProofAudit(checker, record, Path(directory), profile=profile)
        with audit.issue() as issuer:
            inputs, pin = issuer.publish("laws", project, ["laws/Ticket.lymx"], "laws", side="lemmas")
            issuer.export(law, inputs, pin)
            shutil.rmtree(issuer.directory / "lemmas")
            gate, owner = issuer.publish("gate", project, ["gate/Check.lym"], dependencies=issuer.libraries)
            for name in (chosen, prepared, plain, assigned):
                issuer.export(name, gate, owner)
            worker = issuer.export_worker("gate.inspect", gate, owner)
        audit.verify("unrelated", plain, package=[axiom],
                     declarations={(owner, "gate"): (1, [plain]), (pin, "laws"): (7, [])})
        audit.verify("reference", assigned, package=[axiom])
        audit.reject("unrelatedLaw", plain, [law], "unrelated proof")
        audit.reject("premature", prepared, [law], "unrelated proof")
        for stage, name, workers in [("direct", chosen, []), ("body", prepared, [worker])]:
            common = dict(workers=workers, required_workers=workers, package=[axiom])
            audit.verify(stage, name, pending={law: pin}, claims={law: [axiom]}, **common)
            audit.reject(stage + "Missing", name, [], f"unverified external theorems: [{law}]", workers=workers)
            paths = audit.verify(stage + "Complete", name, [law], verified=[law], actual=[axiom], **common)
            path, = [line for line in paths if line.endswith(f" -> {law} -> {axiom}")]
            if " -> laws.Ticket.custom -> " not in path:
                raise RuntimeError(f"missing constructor type dependency: {path}")


def worker_case(checker, record, *, profile=False):
    with tempfile.TemporaryDirectory(prefix="lym-evidence-") as temporary:
        audit = ProofAudit(checker, record, Path(temporary), profile=profile)
        target = "thirdparty.sameEntryAndGrowth"
        first, second = "laws.sameReceiver", "laws.issuedRowsSurviveUpdate"
        with audit.issue() as issuer:
            provider, owner = issuer.publish("act", WORKERS / "provider", ["act/Meter.lym", "act/Entries.lymx"])
            worker = issuer.export_worker("act.record", provider, owner)
            unrelated = issuer.export_worker("act.clear", provider, owner)
            shutil.rmtree(issuer.directory / "provider")
            author, signature = issuer.publish("laws", WORKERS / "proof-author", ["laws/Updates.lymx"],
                                               "author", side="author", dependencies=issuer.libraries)
            for name in (first, second):
                issuer.export(name, author, signature)
            shutil.rmtree(issuer.directory / "author")
            client = issuer.sources(WORKERS / "client", "client", ["thirdparty/Use.lymx"], issuer.libraries)
            issuer.export(target, client)

        authors = (first, second)
        pending = dict.fromkeys(authors, signature)
        entry = f"dependency {target} -> act.recordEntry -> {worker}.$linkedEntry"
        audit.verify("clientOnly", target, pending=pending, required_workers=[worker],
                     paths=[entry, *(f"dependency {target} -> {t}" for t in sorted(authors))])
        audit.verify("authorOnly", target, authors, verified=authors, required_workers=[worker], paths=[entry])
        audit.reject("missingImplementation", target, authors, f"unverified worker implementations: [{worker}]")
        audit.reject("unrelatedImplementation", target, authors, f"unrelated worker for '{unrelated}'",
                     workers=[worker, unrelated])
        audit.verify("implementationFirst", target, workers=[worker], required_workers=[worker], pending=pending)
        audit.verify("completeEvidence", target, authors, verified=authors, required_workers=[worker],
                     workers=[worker], paths=[entry])


def implementation_case(folder, provider_path, client_path, target, rejections, provider_rejections=(), *,
                        shared=(), separate=(), published_request=False):
    project = IMPLEMENTATIONS / folder
    proofs = [*shared, *separate]

    def verify(checker, record, *, profile=False):
        with tempfile.TemporaryDirectory(prefix="lym-evidence-") as temporary:
            audit = ProofAudit(checker, record, Path(temporary), profile=profile)
            with audit.issue() as issuer:
                provider, owner = issuer.publish("nested", project, [provider_path])
                check_rejections(checker, provider, issuer.directory, issuer.environment, audit.elapsed, provider_rejections)
                worker = issuer.export_worker("nested.caller", provider, owner)
                for proof in proofs:
                    issuer.export(proof, provider, owner)
                shutil.rmtree(issuer.directory / "provider")
                client = issuer.sources(project, "client", [client_path], issuer.libraries)
                check_rejections(checker, client, issuer.directory, issuer.environment, audit.elapsed, rejections)
                issuer.export(target, client)
            entry = f"dependency {target} -> nested.entry -> {worker}.$linkedEntry"
            if proofs:
                opaque = [] if published_request else [f"{worker}.$linkedEntry"]
                audit.verify("clientOnly", target, pending=dict.fromkeys(proofs, owner), required_workers=[worker],
                             definitions=opaque, paths=sorted([entry, *(f"dependency {target} -> {t}" for t in proofs)]))
                audit.verify("proofOnly", target, proofs, verified=proofs, required_workers=[worker],
                             definitions=opaque, paths=[entry])
            if shared:
                audit.verify("both", target, proofs, verified=proofs, required_workers=[worker], workers=[worker], paths=[entry])
            if separate:
                audit.verify("workerOnly", target, verified=shared, pending=dict.fromkeys(separate, owner),
                             required_workers=[worker], workers=[worker],
                             paths=sorted([entry, *(f"dependency {target} -> {t}" for t in separate)]))
                audit.reject("missingProof", target, (), f"unverified external theorems: {names(separate)}",
                             workers=[worker])
            audit.reject("missingImplementation", target, proofs, f"unverified worker implementations: [{worker}]")
            audit.verify("completeEvidence", target, separate, verified=proofs, required_workers=[worker], workers=[worker],
                         paths=[entry])
    return verify


def relocation_case(checker, record, *, profile=False):
    """Reissue the provider under another root and use its evidence for the original customer."""
    project = IMPLEMENTATIONS / "helpers"
    law, target = "nested.removeZero", "used.prepared"
    with tempfile.TemporaryDirectory(prefix="lym-evidence-") as directory:
        receiver = Path(directory)
        audit = ProofAudit(checker, record, receiver, profile=profile)
        with audit.issue() as issuer:
            provider, owner = issuer.publish("nested", project, ["nested/Proofs.lym"])
            worker = issuer.export_worker("nested.caller", provider, owner)
            issuer.export(law, provider, owner)
            shutil.rmtree(issuer.directory / "provider")
            client = issuer.sources(project, "client", ["used/Proofs.lymx"], issuer.libraries)
            issuer.export(target, client)

        # The second issuer gets only the sources. Pin it to the first publication.
        relocated = {}

        def reissued(stage, **fields):
            relocated.update(fields)
            record(f"relocated.{stage}", relocated=relocated.copy())

        other = receiver / "new"
        other.mkdir()
        moved = ProofAudit(checker, reissued, other, profile=profile)
        with moved.issue() as issuer:
            provider, pin = issuer.publish("nested", project, ["nested/Proofs.lym"], side="elsewhere/sources")
            if owner != pin:
                raise RuntimeError(f"relocated publication differs: {owner} vs {pin}")
            symbol = issuer.export_worker("nested.caller", provider, owner)
            issuer.export(law, provider, owner)
        if (worker != symbol or audit.worker_files != moved.worker_files or audit.files[law] != moved.files[law]):
            raise RuntimeError("relocated attachment identity changed")
        # Verify the original customer against only the reissued attachments.
        for name, old, new in [(law, audit.proofs, moved.proofs), (worker, audit.workers, moved.workers)]:
            Path(old[name][0]).unlink()
            old[name] = new[name]
        audit.verify("completeEvidence", target, [law], verified=[law], required_workers=[worker], workers=[worker])


def linked_worker_case(checker, record, *, profile=False):
    """The inner computation occurs only in a checked, erased argument of the outer worker."""
    project = IMPLEMENTATIONS / "linked"
    target = "used.prepared"
    with tempfile.TemporaryDirectory(prefix="lym-evidence-") as directory:
        audit = ProofAudit(checker, record, Path(directory), profile=profile)
        with audit.issue() as issuer:
            origin, signature = issuer.publish("origin", project, ["origin/Advance.lym"], "origin")
            inner = issuer.export_worker("origin.advance", origin, signature)
            shutil.rmtree(issuer.directory / "provider")
            source, owner = issuer.publish("outer", project, ["outer/Claim.lym"], "outer", dependencies=issuer.libraries)
            check_rejections(checker, source, issuer.directory, issuer.environment, audit.elapsed, [
                ("wrongArgument", "eqRefl((begin(n)", "eqRefl((begin(0)", ["type mismatch"]),
            ])
            outer = issuer.export_worker("outer.caller", source, owner)
            shutil.rmtree(issuer.directory / "provider")
            client = issuer.sources(project, "customer", ["used/Prepared.lymx"], issuer.libraries)
            issuer.export(target, client)

        entry = f"dependency {target} -> outer.entry -> {outer}.$linkedEntry"
        nested = f"{entry} -> {outer} -> origin.begin -> {inner}.$linkedEntry"
        audit.verify("clientOnly", target, required_workers=[outer], definitions=[outer + ".$linkedEntry"], paths=[entry])
        audit.reject("unreachable", target, [], f"unrelated worker for '{inner}'", workers=[inner])
        audit.verify("outerOnly", target, required_workers=[inner, outer], workers=[outer],
                     definitions=[inner + ".$linkedEntry"], paths=[nested, entry])
        audit.reject("missingInner", target, [], f"unverified worker implementations: [{inner}]", workers=[outer])
        for stage, workers in [("completeEvidence", [outer, inner]), ("reversed", [inner, outer])]:
            audit.verify(stage, target, required_workers=workers, workers=workers, paths=[nested, entry])


def deployment_case(checker, record, *, profile=False):
    """Three source modules in one publication. The two outer code rows share the leaf."""
    target = "used.prepared"
    linked = IMPLEMENTATIONS / "linked"
    with tempfile.TemporaryDirectory(prefix="lym-evidence-") as directory:
        audit = ProofAudit(checker, record, Path(directory), profile=profile)
        with audit.issue() as issuer:
            origin = issuer.sources(linked, "provider", ["origin/Advance.lym"])
            inputs = issuer.sources(IMPLEMENTATIONS / "deployment", "provider", [
                "outer/Direct.lym", "middle/Repeat.lym",
            ]) + [origin[-1]]
            pin = issuer.publish_inputs("deployment", inputs)
            leaf, middle, outer = [issuer.export_worker(name, inputs, pin)
                                   for name in ("origin.advance", "middle.twice", "outer.caller")]
            shutil.rmtree(issuer.directory / "provider")
            client = issuer.sources(linked, "customer", ["used/Prepared.lymx"], issuer.libraries)
            issuer.export(target, client)

        verify_deployment(audit, target, outer, middle, leaf)


def separate_deployment_case(checker, record, *, profile=False):
    """Each issuer sees only the preceding public files and explicitly pinned code."""
    deployed_callers(checker, record, "linked", profile)


def private_deployment_case(checker, record, *, profile=False):
    """Two issuers use the same private data family through the leaf implementation."""
    deployed_callers(checker, record, "private-types", profile)


def deployed_callers(checker, record, origin, profile):
    target = "used.prepared"
    linked = IMPLEMENTATIONS / "linked"
    deployment = IMPLEMENTATIONS / "deployment"
    with tempfile.TemporaryDirectory(prefix="lym-evidence-") as directory:
        audit = ProofAudit(checker, record, Path(directory), profile=profile)
        with audit.issue() as issuer:
            def publish(name, fixtures, source, implementations=()):
                module = name.split(".")[0]
                code = [arg for symbol in implementations for arg in ("--with-worker", *audit.workers[symbol])]
                inputs, pin = issuer.publish(module, fixtures, [source], module, dependencies=[*issuer.libraries, *code])
                if origin == "private-types" and module == "middle":
                    check_rejections(checker, inputs, issuer.directory, issuer.environment, audit.elapsed, [
                        ("hiddenInCaller", "import origin.advance", "import origin.advance\nimport origin.Box", ["Box"]),
                        ("aliasInCaller", "import origin.advance", "import origin.advance\nimport origin.Payload", ["Payload"]),
                    ])
                worker = issuer.export_worker(name, inputs, pin)
                shutil.rmtree(issuer.directory / "provider")
                return worker

            leaf = publish("origin.advance", IMPLEMENTATIONS / origin, "origin/Advance.lym")
            middle = publish("middle.twice", deployment, "middle/Repeat.lym", [leaf])
            outer = publish("outer.caller", deployment, "outer/Direct.lym", [middle, leaf])
            client = issuer.sources(linked, "customer", ["used/Prepared.lymx"], issuer.libraries)
            if origin == "private-types":
                check_rejections(checker, client, issuer.directory, issuer.environment, audit.elapsed, [
                    ("hiddenInClient", "import outer.entry", "import outer.entry\nimport origin.Path", ["Path"]),
                    ("aliasInClient", "import outer.entry", "import outer.entry\nimport origin.Payload", ["Payload"]),
                    ("wrongPreparation", "prepare)(to)", "prepare)(Nat.Succ(to))", ["type mismatch"]),
                ])
            issuer.export(target, client)

        verify_deployment(audit, target, outer, middle, leaf)


def verify_deployment(audit, target, outer, middle, leaf):
    entry = f"dependency {target} -> outer.entry -> {outer}.$linkedEntry"
    paths = [f"{entry} -> {outer} -> {name}.$linkedEntry" for name in (middle, leaf)] + [entry]
    audit.verify("clientOnly", target, required_workers=[outer], definitions=[outer + ".$linkedEntry"], paths=[entry])
    for stage, missing, supplied in [("missingMiddle", middle, leaf), ("missingLeaf", leaf, middle)]:
        pin = audit.worker_files[missing]["publication"]
        audit.reject(stage, target, [], f"missing implementation of '{missing}' from publication {pin}", workers=[outer, supplied])
    for stage, workers in [("completeEvidence", [outer, middle, leaf]), ("reversed", [leaf, middle, outer])]:
        audit.verify(stage, target, required_workers=workers, workers=workers, paths=paths)


def specialized_deployment_case(checker, record, *, profile=False):
    """Check a private polymorphic helper and the external theorem used by its calling worker."""
    project = IMPLEMENTATIONS / "specialized"
    target, law = "used.prepared", "laws.exchange"
    axiom = "lym.logic.extensionality.propExt"
    with tempfile.TemporaryDirectory(prefix="lym-evidence-") as directory:
        audit = ProofAudit(checker, record, Path(directory), profile=profile)
        with audit.issue() as issuer:
            inputs, pin = issuer.publish("laws", IMPLEMENTATIONS / "external", ["laws/Exchange.lymx"], "laws")
            issuer.export(law, inputs, pin)
            shutil.rmtree(issuer.directory / "provider")
            origin, signature = issuer.publish("origin", project, ["origin/Advance.lym"], "origin",
                                               dependencies=issuer.libraries)
            check_rejections(checker, origin, issuer.directory, issuer.environment, audit.elapsed, [
                ("wrongType", "keep<Type>(Nat)", "keep<Type>(Bool)", ["type mismatch"]),
            ])
            inner = issuer.export_worker("origin.advance", origin, signature)
            shutil.rmtree(issuer.directory / "provider")
            code = ["--with-worker", *audit.workers[inner]]
            source, owner = issuer.publish("outer", project, ["outer/Forward.lym"], "outer",
                                           dependencies=[*issuer.libraries, *code])
            outer = issuer.export_worker("outer.caller", source, owner)
            shutil.rmtree(issuer.directory / "provider")
            client = issuer.sources(IMPLEMENTATIONS / "linked", "customer", ["used/Prepared.lymx"], issuer.libraries)
            issuer.export(target, client)

        symbol = f"{outer}.$linkedEntry"
        entry = f"dependency {target} -> outer.entry -> {symbol}"
        nested = f"{entry} -> {outer} -> {inner}.$linkedEntry"
        workers = [outer, inner]
        audit.verify("clientOnly", target, package=[axiom], definitions=[symbol],
                     required_workers=[outer], claims={symbol: [axiom]}, paths=[entry])
        audit.reject("premature", target, [law], f"unrelated proof for '{law}'")
        audit.reject("missingLaw", target, [], f"unverified external theorems: [{law}]", workers=workers)
        paths = audit.verify("implementationFirst", target, workers=workers, required_workers=workers,
                             package=[axiom], pending={law: pin}, claims={law: [axiom]})
        path, = [line for line in paths if line.endswith(f" -> {law}")]
        private = path.removeprefix(f"{nested} -> {inner} -> ").removesuffix(f" -> {law}")
        if entry not in paths or nested not in paths or not re.fullmatch(r"origin\.\$private[0-9a-f]+\.reorder", private):
            raise RuntimeError(f"unexpected deployment proof dependency: {paths}")
        audit.verify("completeEvidence", target, [law], verified=[law], required_workers=workers, workers=workers,
                     package=[axiom], actual=[axiom], paths=[f"{path} -> {axiom}", nested, entry])


def external_worker_case(checker, record, *, profile=False):
    """Only the worker body knows which third-party theorem justifies the static argument."""
    project = IMPLEMENTATIONS / "external"
    axiom = "lym.logic.extensionality.propExt"
    target, law, other = "used.prepared", "laws.exchange", "laws.other"
    with tempfile.TemporaryDirectory(prefix="lym-evidence-") as temporary:
        audit = ProofAudit(checker, record, Path(temporary), profile=profile)
        with audit.issue() as issuer:
            inputs, pin = issuer.publish("laws", project, ["laws/Exchange.lymx"], "laws", side="lemmas")
            for name in (law, other):
                issuer.export(name, inputs, pin)
            shutil.rmtree(issuer.directory / "lemmas")
            provider, owner = issuer.publish("nested", project, ["nested/Bump.lym"], dependencies=issuer.libraries)
            check_rejections(checker, provider, issuer.directory, issuer.environment, audit.elapsed, [
                ("backwards", "exchange(n == 0, n == 1)", "exchange(n == 1, n == 0)", ["type mismatch"]),
            ])
            worker = issuer.export_worker("nested.caller", provider, owner)
            shutil.rmtree(issuer.directory / "provider")
            client = issuer.sources(project, "client", ["used/Prepared.lymx"], issuer.libraries)
            issuer.export(target, client)
        symbol = f"{worker}.$linkedEntry"
        entry = f"dependency {target} -> nested.entry -> {symbol}"
        audit.verify("clientOnly", target, package=[axiom], definitions=[symbol],
                     required_workers=[worker], claims={symbol: [axiom]}, paths=[entry])
        audit.reject("premature", target, [law], f"unrelated proof for '{law}'")
        audit.reject("sameType", target, [other], f"unrelated proof for '{other}'", workers=[worker])
        audit.reject("missingLaw", target, [], f"unverified external theorems: [{law}]", workers=[worker])
        paths = audit.verify("implementationFirst", target, workers=[worker], required_workers=[worker],
                             package=[axiom], pending={law: pin}, claims={law: [axiom]})
        # The private identifier carries the issuer's source identity. The very same
        # declaration must occur on the path extended by the independent proof.
        path, = [line for line in paths if line.endswith(f" -> {law}")]
        prefix = f"{entry} -> {worker} -> "
        private = path.removeprefix(prefix).removesuffix(f" -> {law}")
        if entry not in paths or not re.fullmatch(r"nested\.\$private[0-9a-f]+\.reorder", private):
            raise RuntimeError(f"unexpected worker proof dependency: {paths}")
        audit.verify("completeEvidence", target, [law], verified=[law], required_workers=[worker], workers=[worker],
                     package=[axiom], actual=[axiom], paths=[f"{path} -> {axiom}", entry])


def polynomial_case(checker, record, *, profile=False):
    # Each arithmetic step includes the same-publication lemmas used in its proof.
    shared = ("algebra.orderedSumSound", "algebra.evaluateSum")
    check_case(checker, record, "algebra",
               ["algebra/Ring.lymx", "algebra/SortedFold.lymx", "algebra/Polynomial.lymx", "algebra/Certificates.lymx"],
               ["client/Ring.lymx", "client/Natural.lymx", "client/Basic.lymx"],
               "algebra.agree", "client.automatedSquare",
               variants=(("natural", "client.naturalSquare"),),
               controls=(("sharedParents", "client.shared"), ("roundTrip", "client.roundTrip"),
                         ("inheritedParent", "client.inheritedParent")),
               independent=(("strategy", "strategy/Ring.lymx"),),
               additional_proofs=(("algebra.normalizedAdd", shared),
                                  ("algebra.normalizedMul", (*shared, "algebra.evaluateExpansion"))),
               provider_root=POLYNOMIAL, client_root=POLYNOMIAL, inspect_client=check_polynomial, profile=profile)


def recursion_case(checker, record, *, profile=False):
    with tempfile.TemporaryDirectory(prefix="lym-evidence-") as temporary:
        audit = ProofAudit(checker, record, Path(temporary), profile=profile)
        unfold, target, concrete = "stride.unfold", "client.next", "client.four"
        with audit.issue() as issuer:
            provider, owner = issuer.publish("stride", RECURSION, ["stride/Countdown.lymx"])
            check_rejections(checker, provider, issuer.directory, issuer.environment, audit.elapsed, [
                ("wrongEdge", "call(k, decrease(k))", "call(k, ltSucc(k))", ["type mismatch"]),
                ("wrongLength", "call(k, decrease(k))", "call(Succ(k), ltSucc(Succ(k)))", ["type mismatch"]),
            ])
            client = issuer.sources(RECURSION, "client", ["client/Countdown.lymx"], issuer.libraries)
            check_rejections(checker, client, issuer.directory, issuer.environment, audit.elapsed, [
                ("wrongHead", "Chain.push<k>(k, countdown(k))", "Chain.push<k>(Succ(k), countdown(k))", ["type mismatch"]),
                ("noAgreement", "step, respects, left, right", "step, left, right", ["type mismatch"]),
                ("wrongMap", "f(item), mapChain(f, rest)", "item, mapChain(f, rest)", ["type mismatch"]),
                ("outerIndex", "explicitMap<k>(f, rest)", "explicitMap<n>(f, rest)", ["index does not match the smaller field"]),
                ("wrongOutput", "[2, 1], [2, 1, 0]", "[2, 1], [2, 1]", ["type mismatch"]),
            ])
            for name in (target, concrete, "client.actualEdge", "client.anyWitness", "client.readMap",
                         "client.explicitSame", "client.observed"):
                issuer.export(name, client)
            requests = issuer.dependencies(concrete)
            decrease, = requests
            if (not decrease.startswith("stride.$private") or not decrease.endswith(".decrease")
                    or requests[decrease] != owner):
                raise RuntimeError(f"unexpected descent support for {concrete}: {requests}")
            issuer.export(decrease, provider, owner, support=True)
            issuer.export(unfold, provider, owner)
        audit.verify("abstract", "client.actualEdge")
        audit.verify("independent", "client.anyWitness")
        audit.verify("concreteOnly", concrete, pending={decrease: owner})
        audit.verify("computation", concrete, [decrease])
        audit.verify("preserveValues", "client.readMap")
        audit.verify("explicitIndex", "client.explicitSame")
        audit.verify("readCountdown", "client.observed", [decrease])
        audit.verify("clientOnly", target, pending={decrease: owner, unfold: owner})
        audit.verify("afterDecrease", target, [decrease], pending={unfold: owner})
        audit.verify("withProvider", target, [decrease, unfold], verified={unfold})


def edges_case(checker, record, *, profile=False):
    with tempfile.TemporaryDirectory(prefix="lym-evidence-") as temporary:
        audit = ProofAudit(checker, record, Path(temporary), profile=profile)
        equation = "edges.descendStep"
        with audit.issue() as issuer:
            provider, owner = issuer.publish("edges", RECURSION, ["edges/Descend.lymx"])
            check_rejections(checker, provider, issuer.directory, issuer.environment, audit.elapsed, [
                ("partial", "below(y, edge)", "below(y)", ["recursive field needs all 2 arguments"]),
                ("wrongEdge", "below(y, edge)", "below(at, edge)", ["type mismatch"]),
                ("wrongIndex", "B, y>(below", "B, at>(below", ["index does not match the smaller field"]),
                ("rebuilt", "below(y, edge)", "AccessibilityTree.step<A, r, at>(below)", ["direct smaller constructor field"]),
            ])
            issuer.export(equation, provider, owner)
            shutil.rmtree(issuer.directory / "provider")
            client = issuer.sources(RECURSION, "client", ["client/Descend.lymx"], issuer.libraries)
            check_rejections(checker, client, issuer.directory, issuer.environment, audit.elapsed, [
                ("noInduction", "ih(y, edge)", "eqRefl(descend<A, r, B, y>(below(y, edge), step))", ["type mismatch"]),
                ("wrongValue", "height(3) == 5", "height(3) == 4", ["type mismatch"]),
            ])
            issuer.export("client.agrees", client)
            issuer.export("client.three", client)
        audit.verify("concrete", "client.three")
        audit.verify("clientOnly", "client.agrees", pending={equation: owner})
        audit.verify("withProvider", "client.agrees", [equation], verified={equation})


def series_case(checker, record, *, profile=False):
    with tempfile.TemporaryDirectory(prefix="lym-evidence-") as temporary:
        audit = ProofAudit(checker, record, Path(temporary), profile=profile)
        with audit.issue() as issuer:
            provider, owner = issuer.publish("step", RECURSION, ["step/Series.lymx"])
            check_rejections(checker, provider, issuer.directory, issuer.environment, audit.elapsed, [
                ("wrongWitness", "natAccessibility(n)", "natAccessibility(Zero)", ["AccessibilityTree"]),
                ("wrongIndex", "next(second), k", "next(second), Succ(Succ(k))", ["declared decrease"]),
                ("wrongPremise", "k, next, true", "k, next, false", ["precondition"]),
            ])
            client = issuer.sources(RECURSION, "client", ["client/Series.lymx"], issuer.libraries)
            check_rejections(checker, client, issuer.directory, issuer.environment, audit.elapsed, [
                ("wrongStep", "f(f(x))", "f(x)", ["type mismatch"]),
                ("wrongOutput", "10, 11, 12", "10, 12, 11", ["type mismatch"]),
            ])
            issuer.export("client.three", client)
            issuer.export("client.five", client)
            requests = issuer.dependencies("client.three")
            lower, = requests
            if not lower.startswith("step.$private") or not lower.endswith(".lower") or requests[lower] != owner:
                raise RuntimeError(f"unexpected descent support for client.three: {requests}")
            issuer.export(lower, provider, owner, support=True)
        for label in ("three", "five"):
            audit.verify(f"{label}Only", f"client.{label}", pending={lower: owner})
            audit.verify(f"{label}WithProvider", f"client.{label}", [lower])


def trail_case(checker, record, *, profile=False):
    with tempfile.TemporaryDirectory(prefix="lym-evidence-") as temporary:
        audit = ProofAudit(checker, record, Path(temporary), profile=profile)
        names = ("unfold", "turnOnce", "atZero", "odd", "even")
        with audit.issue() as issuer:
            provider, _ = issuer.publish("route", RECURSION, ["route/Trail.lymx"])
            check_rejections(checker, provider, issuer.directory, issuer.environment, audit.elapsed, [
                ("unchanged", "Cursor(k, !light)", "Cursor(Succ(k), !light)", ["declared decrease"]),
                ("badRank", "height(c) }", "c.light }", ["Nat measure"]),
            ])
            shutil.rmtree(issuer.directory / "provider")
            client = issuer.sources(RECURSION, "client", ["client/Trail.lymx"], issuer.libraries)
            check_rejections(checker, client, issuer.directory, issuer.environment, audit.elapsed, [
                ("noAgreement", "(turn, agrees)", "(turn, turn)", ["type mismatch"]),
                ("wrongTurn", "== finish(Cursor(k, !light))", "== finish(Cursor(k, light))", ["type mismatch"]),
                ("wrongResult", "route(9, true) == false", "route(9, true) == true", ["type mismatch"]),
            ])
            for name in names:
                issuer.export(f"client.{name}", client)
        for name in names:
            audit.verify(name, f"client.{name}", verified={"client.unfold"} if name == "turnOnce" else ())


def blocks_case(checker, record, *, profile=False):
    with tempfile.TemporaryDirectory(prefix="lym-evidence-") as temporary:
        audit = ProofAudit(checker, record, Path(temporary), profile=profile)
        names = ("order", "both", "first", "last", "neither")
        with audit.issue() as issuer:
            issuer.publish("step", RECURSION, ["step/Series.lymx"], "series", side="series")
            shutil.rmtree(issuer.directory / "series")
            provider, _ = issuer.publish("fill", RECURSION, ["fill/Blocks.lymx"], dependencies=issuer.libraries)
            check_rejections(checker, provider, issuer.directory, issuer.environment, audit.elapsed, [
                ("sameLeft", "front, k, back, right", "front, Succ(k), back, right", ["declared decrease"]),
                ("sameRight", "Zero, back, j", "Zero, back, Succ(j)", ["declared decrease"]),
                ("wrongPremise", "back, right, true", "back, right, false", ["precondition"]),
                ("wrongLength", "plus(k, right)>(front", "plus(k, Succ(right))>(front", ["type mismatch"]),
            ])
            shutil.rmtree(issuer.directory / "provider")
            client = issuer.sources(RECURSION, "client", ["client/Series.lymx", "client/Blocks.lymx"], issuer.libraries)
            check_rejections(checker, client, issuer.directory, issuer.environment, audit.elapsed, [
                ("wrongOrder", "(x, 1, y, 2", "(y, 1, x, 2", ["type mismatch"]),
                ("wrongCount", "[3, 3, 7, 7, 7]", "[3, 3, 7, 7]", ["type mismatch"]),
            ])
            for name in names:
                issuer.export(f"client.{name}", client)
        for name in names:
            audit.verify(name, f"client.{name}")


def finite_case(checker, record, *, profile=False):
    base = "fixture.quotient"
    prop, sound = "lym.logic.extensionality.propExt", "lym.quotient.quotSound"
    package = {prop, sound}
    ext, contains, decide = "finite.finsetExt", "finite.containsInsert", "finite.hasIff"
    growth, repeat, swap = "finite.sizeInsertFresh", "finite.sizeInsertPresent", f"{base}.swapAdjacent"
    equality, commute, observed = "client.equalByMembers", "client.insertCommutes", "client.observed"
    with tempfile.TemporaryDirectory(prefix="lym-evidence-") as temporary:
        audit = ProofAudit(checker, record, Path(temporary), profile=profile)
        with audit.issue() as issuer:
            multiset, lower = issuer.publish(base, PACKAGES, ["fixture/quotient/Multiset.lymx"],
                                              "publishMultiset", side="base")
            finite, upper = issuer.publish("finite", FINITE, ["finite/Predicates.lymx", "finite/Extensionality.lymx",
                                                              "finite/Insert.lymx"], dependencies=issuer.libraries)
            client = issuer.sources(FINITE, "client", ["client/Extensionality.lymx", "client/Insert.lymx",
                                                       "client/Run.lymx"], issuer.libraries)
            issuer.export(observed, client)
            requests = issuer.dependencies(observed)

            def private(module, publication, field):
                matches = [name for name, owner in requests.items() if owner == publication
                           and name.startswith(f"{module}.$private") and name.endswith(f".{field}")]
                if len(matches) != 1:
                    raise RuntimeError(f"expected one support request for {module}.{field}: {requests}")
                return matches[0]

            right, left, size = (private(base, lower, field)
                                 for field in ("appendRightStable", "leftCompatible", "sizeStable"))
            fresh = private("finite", upper, "freshPrepend")
            agree = private("finite", upper, "decisionsAgree")
            issuer.export(swap, multiset, lower)
            for name in (right, left, size):
                issuer.export(name, multiset, lower, support=True)
            for name in (ext, contains, decide, growth, repeat):
                issuer.export(name, finite, upper)
            issuer.export(fresh, finite, upper, support=True)
            for name in (equality, commute, "client.freshSize", "client.repeatedSize"):
                issuer.export(name, client)

        # The same two private multiset obligations arise both directly and inside the new proofs.
        predicates = {"finite.distinctStable", "finite.inListStable"}
        predicate_claims = {name: {prop} for name in predicates}
        ext_proofs = {*predicates, ext, "finite.memberPrepend"}
        insert_proofs = {*predicates, decide, "finite.nodupPrepend"}
        lower_pending = {right: lower, left: lower, swap: lower}
        lower_claims = {left: {sound}, swap: {sound}}
        audit.verify("equalityOnly", equality, package=package, pending={key: upper for key in [*predicates, ext]},
                     claims={**predicate_claims, ext: package})
        audit.verify("equalityWithFinite", equality, [ext], package=package, actual=package, verified=ext_proofs,
                     pending=lower_pending, claims=lower_claims)
        audit.verify("equalityComplete", equality, [ext, swap, right, left], package=package, actual=package,
                     verified={*ext_proofs, swap})

        direct = {right: lower, left: lower, **{key: upper for key in [*predicates, agree, fresh, decide]}}
        claims = {**predicate_claims, left: {sound}, fresh: package, decide: {prop}}
        both = {*ext_proofs, *insert_proofs, contains}
        audit.verify("commuteOnly", commute, package=package, actual={sound},
                     pending={**direct, ext: upper, contains: upper}, claims={**claims, ext: package, contains: package})
        audit.verify("commuteWithFinite", commute, [ext, contains], package=package, actual=package, verified=both,
                     pending=lower_pending, claims=lower_claims)
        audit.verify("commuteComplete", commute, [ext, contains, swap, right, left], package=package, actual=package,
                     verified={*both, swap})

        if requests != {**direct, size: lower}:
            raise RuntimeError(f"unexpected support requests for {observed}: {requests}")
        audit.verify("observedOnly", observed, package=package, actual={sound}, pending=requests, claims=claims)
        audit.reject("missingSize", observed, [decide, fresh, right, left], f"unverified external theorems: [{size}]")
        audit.verify("observedComplete", observed, [decide, fresh, right, left, size], package=package,
                     actual=package, verified=insert_proofs)
        for stage, theorem, helper in [("freshSize", growth, "finite.cardPrepend"),
                                       ("repeatedSize", repeat, "finite.insertPresent")]:
            audit.verify(stage, f"client.{stage}", [theorem, right, left, size], package=package, actual=package,
                         verified={*insert_proofs, theorem, helper})


def check_history(checker, inputs, issuer, environment, record):
    elapsed = {}
    check_rejections(checker, inputs, issuer, environment, elapsed, [
        ("wrongPrevious", "collect<t, k, e>", "collect<a, b, c>", ["index does not match the smaller field"]),
        ("missingCall", "count(relabel(f, log)) == count(log)", "count(log) == count(log)", ["pattern did not match"]),
        ("missingInduction", "congrArg(Succ, count(relabel(f, prior)), count(prior), ih)", "refl", ["type mismatch"]),
        ("wrongBuilder", "Piece<Nat, i> #transparent = Piece.at", "Piece<Nat, i> #transparent = Piece.at<Bool>", ["mismatch"]),
        ("splitDeclared", "numbered(1, n)", "numbered(1)(n)", ["needs 2 arguments"]),
        ("splitImported", "tagPiece(6, Succ(n))", "tagPiece(6)(Succ(n))", ["needs 2 arguments"]),
        ("wrongOrder", "1, 9, 0, 8", "1, 8, 0, 9", ["type mismatch"]),
    ])
    record("history", rejectionSeconds=elapsed)


def example(*args, **kwargs):
    return lambda checker, record, profile=False: check_case(checker, record, *args, profile=profile, **kwargs)


CONTRACT_CLAIM = """checked(flag: Flag,x: Nat,n: Nat,fail: Bool,issue: RuntimeException):
    And<observed(flag,x,n,fail,issue) == entry(flag,x,n,fail,issue),
        exactExit(observed(flag,x,n,fail,issue),mark(flag,fail),outcome(x,fail,issue))>"""


CASES = {
    "materials": materials_case,
    "importedFamily": imported_family_case,
    "finiteSets": finite_case,
    "polynomial": polynomial_case,
    "worker": worker_case,
    "externalWorker": external_worker_case,
    "linkedWorker": linked_worker_case,
    "deployment": deployment_case,
    "separateDeployment": separate_deployment_case,
    "privateDeployment": private_deployment_case,
    "specializedDeployment": specialized_deployment_case,
    "layouts": implementation_case("layouts", "nested/Workers.lym", "used/Client.lymx", "used.retained", [
        ("privateLayout", "import nested.*", "import nested.*\nimport nested.Scratch", ["Scratch"]),
        ("differentCell", "entry(c, b)", "entry(b, b)", ["type mismatch"]),
    ]),
    "totalCalls": example("selectedhandler", ["selectedhandler/Handler.lymx"], "twice/Compose.lymx",
        "selectedhandler.handlerSatisfies", "twice.twice", provider_root=TOTAL_CALLS, client_root=TOTAL_CALLS,
        rejections=[
            ("differentMachine", "resumed(issue,x,s)", "resumed(Nat.Succ(issue),x,s)", ["type mismatch"]),
            ("differentArgument", ">(handler(issue),y)", ">(handler(issue),!y)", ["type mismatch"]),
            ("unsupportedEntry", "{ y,t,first -> first.left }", "{ y,t,first -> eqRefl(s) }", ["type mismatch"]),
            ("unsupportedTermination", "{ y,t,first -> first.right }", "{ y,t,first -> eqRefl(x) }", ["type mismatch"]),
            ("changedFailure", "post(issue,x,s)> by proof", "post(Nat.Succ(issue),x,s)> by proof", ["type mismatch"]),
        ]),
    "contract": implementation_case("contract", "nested/Choice.lym", "used/Choice.lymx", "used.checked", [
        ("otherReceiver", CONTRACT_CLAIM, CONTRACT_CLAIM.replace("checked(", "checked(other: Flag,").replace(
            "mark(flag,fail)", "mark(other,fail)"), ["type mismatch"]),
        ("otherIssue", CONTRACT_CLAIM, CONTRACT_CLAIM.replace("checked(", "checked(other: RuntimeException,").replace(
            "outcome(x,fail,issue)", "outcome(x,fail,other)"), ["type mismatch"]),
        ("otherItem", "caller<Nat,n>(flag,x,n,fail,issue)", "caller<Nat,n>(flag,0,n,fail,issue)", ["type mismatch"]),
        ("wrongWrite", "mark(flag,fail)", "mark(flag,!fail)", ["type mismatch"]),
        ("otherIndex", "caller<Nat,n>", "caller<Nat,0>", ["type mismatch"]),
        ("otherExit", "outcome(x,fail,issue)", "outcome(x,!fail,issue)", ["type mismatch"]),
    ], provider_rejections=[
        ("wrongPrecondition", "caller<A,n>", "caller<A,0>", ["type mismatch"]),
        ("wrongState", "flag.failed = fail", "flag.failed = !fail", ["type mismatch"]),
        ("wrongBranch", "if (fail) { throw issue }", "if (!fail) { throw issue }", ["type mismatch"]),
    ], separate=["nested.actual"], published_request=True),
    "members": implementation_case("members", "nested/Members.lym", "used/Members.lym", "used.inspect", [
        ("privateField", "box.read()", "box.left", ["left"]),
        ("differentBase", "alias).prepare)(base)", "alias).prepare)(Nat.Succ(base))", ["type mismatch"]),
    ]),
    "groups": implementation_case("groups", "nested/Recursive.lym", "used/Recursive.lymx", "used.grouped", [
        ("wrongPreparation", "entry(m).prepare)(base)", "entry(m).prepare)(Nat.Succ(base))", ["type mismatch"]),
    ]),
    "measured": implementation_case("measured", "nested/Measured.lym", "used/Measured.lymx", "used.measured", [
        ("wrongPreparation", "prepare)(alternate)", "prepare)(Nat.Succ(alternate))", ["type mismatch"]),
    ], provider_rejections=[
        ("secondEdge", "Succ(caller(k))", "Succ(caller(n))", ["actual measure decreases"]),
    ]),
    "mutualMatch": implementation_case("mutual-match", "nested/Follow.lym", "used/Dispatch.lymx", "used.dispatch", [
        ("wrongBranch", "entry(n, enter, loop)", "entry(n, loop, enter)", ["type mismatch"]),
    ], provider_rejections=[
        ("wrongLabel", "m.last = label", "m.last = 0", ["#ensures"]),
        ("missingWrite", "#modifies { m.calls, m.last }", "#modifies { m.calls }", ["#reads/#modifies"]),
        ("missingStop", "case Route.stop(value)", "case Route.via(_, _, value)", ["missing constructor case"]),
    ]),
    "indexedMatch": implementation_case("indexed-match", "nested/Receive.lym", "used/Receive.lymx", "used.receipt", [
        ("wrongPreparation", "entry(n, v, again)", "entry(v, n, again)", ["type mismatch"]),
    ], provider_rejections=[
        ("wrongLabel", "receive(meter, n, message)", "receive(meter, v, message)", ["type mismatch"]),
        ("wrongField", "m.last = Nat.Succ(slot)", "m.last = Nat.Succ(value)", ["#ensures"]),
        ("missingCase", "case Message.retry(slot, value) => value", "", ["missing constructor case"]),
    ]),
    "indexCoverage": implementation_case("indexed-coverage", "nested/Queue.lym", "used/Queue.lymx", "used.consumed", [
        ("wrongPreparation", "entry(n, x, retry)", "entry(x, n, retry)", ["type mismatch"]),
    ], provider_rejections=[
        ("reachableEnd", "case end(last: A): Queue<A, true, State.finished>",
         "case end(last: A): Queue<A, true, State.pending(0)>", ["missing constructor case", "Queue.end"]),
        ("missingRetry", "case Queue.retry(current, _) => Nat.Succ(current)", "", ["missing constructor case", "Queue.retry"]),
        ("wrongAssignment", "c.last = Nat.Succ(x)", "c.last = Nat.Succ(n)", ["#ensures"]),
    ]),
    "relations": implementation_case("relations", "nested/Route.lym", "used/Prepared.lymx", "used.prepared", [
        ("wrongPreparation", "prepare)(alternate)", "prepare)(Nat.Succ(alternate))", ["type mismatch"]),
    ], provider_rejections=[
        ("wrongWitness", "Nearer, access(c)", "Nearer, access((0, true))", ["AccessibilityTree"]),
        ("unchanged", "walk(m, (k, !light)", "walk(m, (Succ(k), !light)", ["declared decrease"]),
        ("wrongPremise", "(k, !light), true)", "(k, !light), false)", ["precondition"]),
        ("wrongExit", "m.light = light", "m.light = !light", ["#ensures"]),
        ("wrongFootprint", "#modifies { m.count, m.light }", "#modifies { m.light }", ["#reads/#modifies"]),
    ]),
    "relay": implementation_case("relay", "nested/Relay.lym", "used/Relay.lymx", "used.relayed", [
        ("wrongPreparation", "entry(m).prepare)(base)", "entry(m).prepare)(Nat.Succ(base))", ["type mismatch"]),
    ], provider_rejections=[
        ("wrongWitness", "Earlier, access(current)", "Earlier, access(previous)", ["AccessibilityTree"]),
        ("forwardEdge", "right(m, c, (k, !light))", "right(m, (k, !light), c)", ["declared decrease"]),
        ("backEdge", "left((k, !light), m, true)", "left(current, m, true)", ["declared decrease"]),
        ("wrongPremise", "(k, !light), m, true)", "(k, !light), m, false)", ["precondition"]),
        ("mixed", "(at, Nearer, access(at))", "{ at.first }", ["same decrease relation"]),
        ("peerWrite", "#modifies { m.left, m.right, m.last }", "#modifies { m.left, m.last }", ["#reads/#modifies"]),
        ("peerRead", "#reads { m.right, m.left }", "#reads { m.right }", ["#reads/#modifies"]),
        ("missingBounds", "#reads { m.right, m.left } #modifies { m.right, m.left, m.last }", "", ["access induction premise"]),
    ]),
    "exceptions": implementation_case("exceptions", "nested/Recover.lym", "used/Recovered.lymx", "used.recovered", [
        ("wrongClientCarrier", "Unit, RuntimeException", "Unit, Nothing", ["type mismatch"]),
        ("wrongInvocation", "entry(n, fail)", "entry(Nat.Succ(n), fail)", ["type mismatch"]),
    ], provider_rejections=[
        ("wrongEntryCarrier", "Unit, RuntimeException", "Unit, Nothing", ["type mismatch"]),
        ("wrongRaisedPost", "r.done = false", "r.done = true", ["#ensures"]),
        ("unchanged", "run(r, k, fail", "run(r, n, fail", ["declared decrease"]),
        ("wrongReturnedPost", "r.done = true", "r.done = false", ["#ensures"]),
    ]),
    "peers": implementation_case("peers", "nested/Peers.lym", "used/Peers.lymx", "used.decreasing", [
        ("wrongPreparation", "entry(m).prepare)(base)", "entry(m).prepare)(Nat.Succ(base))", ["type mismatch"]),
    ], provider_rejections=[
        ("wrongPacket", "phase(m, 17)", "phase(Succ(n), 17)", ["actual measure does not increase"]),
        ("backEdge", "Succ(caller(k))", "Succ(caller(n))", ["actual measure decreases"]),
    ]),
    "phases": implementation_case("phases", "nested/Phases.lym", "used/Phases.lymx", "used.phased", [
        ("wrongPreparation", "entry(m).prepare)(base)", "entry(m).prepare)(Nat.Succ(base))", ["type mismatch"]),
    ], provider_rejections=[
        ("increase", "prepare(n, 5)", "prepare(Succ(n), 5)", ["actual measure does not increase"]),
        ("samePhase", "finish(seed, n)", "prepare(n, seed)", ["actual measure decreases"]),
        ("backEdge", "Succ(caller(k))", "Succ(caller(n))", ["actual measure decreases"]),
    ]),
    "families": implementation_case("families", "nested/Families.lym", "used/Families.lymx", "used.indexed", [
        ("wrongPreparation", "prepare)(alternate)", "prepare)(Nat.Succ(alternate))", ["type mismatch"]),
    ], provider_rejections=[
        ("wrongIndex", "left(k, allowed)", "left(n, allowed)", ["does not return (nested.Vec k"]),
    ]),
    "relocation": relocation_case,
    "helpers": implementation_case("helpers", "nested/Proofs.lym", "used/Proofs.lymx", "used.prepared", [
        ("wrongPreparation", "plus(base, 0)", "plus(base, 1)", ["rewrite"]),
    ], provider_rejections=[
        ("badHelper", "plusZeroRight(n)", "refl", ["type mismatch"]),
    ], shared=["nested.removeZero"]),
    "subgroup": subgroup_case,
    "contexts": context_case,
    "changes": replacement_case,
    "familyReads": family_case,
    "branchReads": branch_reads_case,
    "ringReads": ring_reads_case,
    "planReads": plan_reads_case,
    "solve": solve_case,
    "rewrite": rewrite_case,
    "equations": equation_case,
    "parents": parent_case,
    "premises": premise_case,
    "category": category_case,
    "unitRules": unit_rules_case,
    "images": example("stages", ["stages/Image.lymx"],
        "client/Image.lymx", "stages.image", "client.selected",
        variants=(("manual", "client.manual"), ("auto", "client.automatic"), ("higher", "client.higher")),
        provider_root=HEURISTIC, client_root=HEURISTIC, inspect_client=check_images,
        independent=(("decide", "decide/Single.lymx"),)),
    "repeated": example("verified", ["verified/Certify.lymx"],
        "client/Certify.lymx", "verified.certify", "client.selected",
        variants=(("manual", "client.pick"), ("auto", "client.automatic"), ("higher", "client.higher")),
        provider_root=HEURISTIC, client_root=HEURISTIC, inspect_client=check_repeated,
        independent=(("decide", "decide/Single.lymx"),)),
    "privateProofs": example("laws", ["laws/Seal.lymx"], "client/Seal.lymx", "laws.returned", "client.used",
        variants=(("higher", "client.higher"),), provider_root=PRIVATE_PROOFS, client_root=PRIVATE_PROOFS),
    "witnesses": example("dependent", ["dependent/Select.lymx"],
        "client/Dependent.lymx", "dependent.choose", "client.selected",
        variants=(("manual", "client.pick"), ("auto", "client.automatic"), ("higher", "client.higher")),
        provider_root=HEURISTIC, client_root=HEURISTIC, inspect_client=check_dependent,
        independent=(("decide", "decide/Pairs.lymx"),)),
    "recursion": recursion_case,
    "edges": edges_case,
    "series": series_case,
    "trail": trail_case,
    "blocks": blocks_case,
    "levels": example("binary", ["binary/Relation.lymx"],
        "client/Relation.lymx", "binary.swap", "client.joined",
        variants=(("symbolic", "client.symbolic"), ("guarded", "client.guarded"), ("concrete", "client.concrete")),
        provider_root=LEVELS, client_root=LEVELS, inspect_client=check_levels,
        independent=(("inspect", "inspect/Reverse.lymx"),)),
    "conversation": example("frame", ["frame/Frame.lymx", "frame/Transfer.lymx", "frame/Conversation.lymx"],
        "client/Conversation.lymx", "frame.mapAppend", "client.restored",
        additional_proofs=(("frame.mapReply", ()),),
        controls=(("planned", "client.planned"), ("selected", "client.selected"), ("higher", "client.higher"),
                  ("counted", "client.counted"), ("quoted", "client.quoted"), ("plain", "client.plain")),
        independent_root=FORMALIZATION / "provider", independent=(("companions", "companions/Induct.lymx"),),
        provider_root=INDEXED, client_root=INDEXED, inspect_client=check_conversation),
    "history": example("frame", ["frame/Frame.lymx", "frame/Transfer.lymx", "frame/History.lymx"],
        "client/History.lymx", "frame.recordMap", "client.countMap",
        controls=(("values", "client.observed"), ("builder", "client.sameBuilder")),
        provider_root=INDEXED, client_root=INDEXED, inspect_client=check_history),
    "frames": example("frame", ["frame/Frame.lymx"],
        "client/Frame.lymx", "frame.pieceIndex", "client.secondIndex",
        controls=(("second", "client.readSecond"), ("end", "client.finished"), ("carry", "client.carried"),
                  ("partial", "client.active"), ("all", "client.general")),
        provider_root=INDEXED, client_root=INDEXED, inspect_client=check_frames,
        independent=(("induction", "induction/Fixed.lymx"),)),
    "transfers": example("frame", ["frame/Frame.lymx", "frame/Transfer.lymx"],
        "client/Transfer.lymx", "frame.pieceIndex", "client.receivedIndex",
        controls=(("read", "client.readReceived"), ("retained", "client.retained"), ("both", "client.eitherDirection"),
                  ("active", "client.inProgress"), ("any", "client.anyTransfer")),
        provider_root=INDEXED, client_root=INDEXED, inspect_client=check_transfers,
        independent=(("induction", "induction/Fixed.lymx"),)),
    "grid": example("grid", ["grid/Mark.lymx"],
        "client/Grid.lymx", "grid.readInterior", "client.inside",
        controls=(("up", "client.upInterior"), ("value", "client.diagonalValue"),
                  ("repeated", "client.diagonal"), ("both", "client.corner"), ("carried", "client.carryInterior"),
                  ("manual", "client.specialize"), ("planned", "client.specializeByPlan")),
        provider_root=INDEXED, client_root=INDEXED, inspect_client=check_grid,
        independent=(("induction", "induction/Fixed.lymx"),)),
    "indexed": example("balanced", ["balanced/Tree.lymx"],
        "client/Mirror.lymx", "balanced.join", "client.generated",
        controls=(("fixed", "client.fixed"), ("left", "client.innerEquation"), ("fork", "client.atFork")),
        variants=(("manual", "client.handwritten"), ("explicit", "client.explicit"),
                  ("nested", "client.nested"), ("generalized", "client.generalized")),
        provider_root=INDEXED, client_root=INDEXED, inspect_client=check_indexed,
        independent=(("induction", "induction/Index.lymx"),)),
    "publishedFoldProof": example("formalization",
        ["algebra/Monoid.lymx", "strategies/Apply.lymx"], "customer/Fold.lymx", "algebra.monoidFoldAppend",
        "customer.explicitUniverse", variants=(("group", "customer.groupedAppend"),),
        controls=(("computation", "customer.selectedFoldResults"), ("dictionary", "customer.abstractRightUnit"),
                  ("abstraction", "customer.everyRightUnit"))),
    "shapes": example("shapes", ["shapes/Tree.lymx"], "branching/Shapes.lymx",
        "shapes.joinEquation", "branching.rebuilt",
        controls=(("planned", "branching.planned"), ("fields", "branching.children"), ("higher", "branching.higher")),
        independent=(("companions", "companions/Induct.lymx"),), inspect_client=check_shapes),
    "nestedTree": example("trees", ["trees/Tree.lymx"],
        ["customer/TreeProofs.lymx", "client/Children.lymx", "client/Paths.lymx"],
        "trees.mapSize", "customer.preservedSize", check_mismatch=True,
        controls=(("byChildren", "client.byChildren"), ("fromLeft", "client.fromLeft"),
                  ("fromRight", "client.fromRight"), ("zero", "client.atZero"), ("one", "client.atOne"),
                  ("zeroPlan", "client.zeroByPlan"), ("unmarkedPlan", "client.unmarkedByPlan"),
                  ("reversed", "client.reversed"), ("onlyZero", "client.onlyZero"),
                  ("noReturn", "client.noReturn"), ("onlyZeroPlan", "client.onlyZeroByPlan")),
        independent=(("companions", "companions/Induct.lymx"), ("paths", "paths/Types.lymx")),
        inspect_client=check_grouped),
    "heuristic": example("one", ["one/Choose.lymx"],
        "client/Select.lymx", "one.atOne", "client.reconsider",
        provider_root=HEURISTIC, client_root=HEURISTIC, inspect_client=check_search,
        independent=(("search", "search/Select.lymx"), ("zero", "zero/Choose.lymx"))),
    "schedule": example("zero", ["zero/Choose.lymx"],
        "client/Schedule.lymx", "zero.atZero", "client.replayFirst",
        variants=(("saved", "client.savedFirst"), ("long", "client.longSaved")),
        provider_root=HEURISTIC, client_root=HEURISTIC, inspect_client=check_schedule,
        independent=(("planner", "planner/Schedule.lymx"), ("one", "one/Choose.lymx"))),
    "retry": example("one", ["one/Choose.lymx"],
        "client/Budget.lymx", "one.atOne", "client.limitExecution",
        provider_root=HEURISTIC, client_root=HEURISTIC, inspect_client=check_retry,
        independent=(("planner", "planner/Schedule.lymx"), ("zero", "zero/Choose.lymx"),
                     ("strategies", "strategies/Retry.lymx"))),
    "multiset": example("fixture.quotient",
        ["fixture/quotient/Multiset.lymx"], "fixture/quotient/client/Swap.lymx",
        "fixture.quotient.swapAdjacent", "fixture.quotient.client.useSwap",
        provider_root=PACKAGES, client_root=PACKAGES, provider_control="fixture.quotient.cardOfList",
        theorem_axiom="lym.quotient.quotSound"),
    "simplification": example("guard", ["guard/Fixed.lymx"],
        "client/Simplify.lymx", "guard.fixed", "client.useBoth",
        provider_root=SIMPLIFICATION, client_root=SIMPLIFICATION, inspect_client=check_simplification,
        independent=(("strategy", "strategy/Simplify.lymx"), ("boxes", "boxes/Rules.lymx", "boxes.remove"))),
}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("checker", type=Path, help="installed lymc-checker/bin/lymc")
    parser.add_argument("report", type=Path, help="output JSON")
    parser.add_argument("--jobs", type=int, choices=(1, 2, 3), default=1, help="independent fixture processes to run at once")
    parser.add_argument("--case", dest="cases", choices=CASES, action="append", help="limit to a named case (repeatable)")
    parser.add_argument("--profile", action="store_true", help="measure JVM stages and compare cold, repeated and restored work")
    args = parser.parse_args()
    selected = set(args.cases or CASES)
    checker = args.checker.resolve(strict=True)
    args.report.parent.mkdir(parents=True, exist_ok=True)
    results = {"complete": False, "scope": {"cases": sorted(selected), "jobs": args.jobs}}
    if args.profile:
        from proof_resources import toolchain
        results["scope"]["profile"] = toolchain(checker)
    lock = Lock()

    def save():
        with tempfile.NamedTemporaryFile(mode="w", dir=args.report.parent, encoding="utf-8", delete=False) as pending:
            json.dump(results, pending, indent=2)
            pending.write("\n")
        os.replace(pending.name, args.report)

    def reporter(key):
        def record(stage, **fields):
            with lock:
                results.setdefault(key, {}).update(fields)
                save()
                print(f"{key} {stage} passed", flush=True)
        return record

    save()
    with ThreadPoolExecutor(max_workers=args.jobs) as pool:
        tasks = [pool.submit(check, checker, reporter(key), profile=args.profile) for key, check in CASES.items() if key in selected]
        for task in as_completed(tasks):
            task.result()
    results["complete"] = True
    save()


if __name__ == "__main__":
    main()
