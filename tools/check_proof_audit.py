"""Check installed proof receipts and replay the evidence without any generation inputs."""

import argparse
import json
import os
import shutil
import tempfile
from concurrent.futures import ThreadPoolExecutor, as_completed
from pathlib import Path
from threading import Lock

from proof_attachments import ProofAudit
from check_tactic_traces import (check_grouped, check_indexed, check_polynomial, check_retry, check_schedule,
                                 check_search, check_simplification)


TESTS = Path(__file__).resolve().parents[1] / "tests"
FORMALIZATION = TESTS / "installed-toolchain/formalization"
HEURISTIC = TESTS / "installed-toolchain/heuristic"
SIMPLIFICATION = TESTS / "installed-toolchain/simplification"
INDEXED = TESTS / "installed-toolchain/indexed"
POLYNOMIAL = TESTS / "installed-toolchain/polynomial"
FINITE = TESTS / "installed-toolchain/finite"
PACKAGES = TESTS / "fixtures/language/packages"
WORKERS = TESTS.parent / "examples/program-contracts/user-proofs"


def check_case(checker, record, module, sources, client, theorem, target, *, controls=(), check_mismatch=False,
               provider_root=FORMALIZATION / "provider", client_root=FORMALIZATION / "client",
               provider_control=None, theorem_axiom="", variants=(), independent=(), inspect_client=None,
               additional_proofs=()):
    package = {theorem_axiom} if theorem_axiom else set()
    with tempfile.TemporaryDirectory(prefix="lym-evidence-") as temporary:
        audit = ProofAudit(checker, record, Path(temporary))
        supplements = {}
        with audit.issue() as issuer:
            # Independent packages cannot import each other, even implicitly through a shared source root.
            for other, source, *proofs in independent:
                inputs, identity = issuer.publish(other, provider_root, [source], f"publish_{other}")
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


def worker_case(checker, record):
    with tempfile.TemporaryDirectory(prefix="lym-evidence-") as temporary:
        audit = ProofAudit(checker, record, Path(temporary))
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


def polynomial_case(checker, record):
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
               provider_root=POLYNOMIAL, client_root=POLYNOMIAL, inspect_client=check_polynomial)


def finite_case(checker, record):
    base = "fixture.quotient"
    prop, sound = "lym.logic.extensionality.propExt", "lym.quotient.quotSound"
    package = {prop, sound}
    ext, contains, decide = "finite.finsetExt", "finite.containsInsert", "finite.hasIff"
    growth, repeat, swap = "finite.sizeInsertFresh", "finite.sizeInsertPresent", f"{base}.swapAdjacent"
    equality, commute, observed = "client.equalByMembers", "client.insertCommutes", "client.observed"
    with tempfile.TemporaryDirectory(prefix="lym-evidence-") as temporary:
        audit = ProofAudit(checker, record, Path(temporary))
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


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("checker", type=Path, help="installed lymc-checker/bin/lymc")
    parser.add_argument("report", type=Path, help="output JSON")
    parser.add_argument("--jobs", type=int, choices=(1, 2, 3), default=1, help="independent fixture processes to run at once")
    args = parser.parse_args()
    checker = args.checker.resolve(strict=True)
    args.report.parent.mkdir(parents=True, exist_ok=True)
    results = {"complete": False}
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
        tasks = [
            pool.submit(finite_case, checker, reporter("finiteSets")),
            pool.submit(polynomial_case, checker, reporter("polynomial")),
            pool.submit(worker_case, checker, reporter("worker")),
            pool.submit(check_case, checker, reporter("indexed"), "balanced", ["balanced/Tree.lymx"],
                        "client/Mirror.lymx", "balanced.join", "client.generated",
                        controls=(("fixed", "client.fixed"),),
                        variants=(("manual", "client.handwritten"), ("explicit", "client.explicit"),
                                  ("nested", "client.nested"), ("generalized", "client.generalized")),
                        provider_root=INDEXED, client_root=INDEXED, inspect_client=check_indexed,
                        independent=(("induction", "induction/Index.lymx"),)),
            pool.submit(check_case, checker, reporter("publishedFoldProof"), "formalization",
                        ["algebra/Monoid.lymx", "strategies/Apply.lymx"], "customer/Fold.lymx", "algebra.monoidFoldAppend",
                        "customer.explicitUniverse", variants=(("group", "customer.groupedAppend"),),
                        controls=(("computation", "customer.selectedFoldResults"), ("dictionary", "customer.abstractRightUnit"),
                                  ("abstraction", "customer.everyRightUnit"))),
            pool.submit(check_case, checker, reporter("nestedTree"), "trees", ["trees/Tree.lymx"],
                        ["customer/TreeProofs.lymx", "client/Children.lymx", "client/Paths.lymx"],
                        "trees.mapSize", "customer.preservedSize", check_mismatch=True,
                        controls=(("byChildren", "client.byChildren"), ("fromLeft", "client.fromLeft"),
                                  ("fromRight", "client.fromRight")),
                        independent=(("companions", "companions/Induct.lymx"), ("paths", "paths/Types.lymx")),
                        inspect_client=check_grouped),
            pool.submit(check_case, checker, reporter("heuristic"), "one", ["one/Choose.lymx"],
                        "client/Select.lymx", "one.atOne", "client.reconsider",
                        provider_root=HEURISTIC, client_root=HEURISTIC, inspect_client=check_search,
                        independent=(("search", "search/Select.lymx"), ("zero", "zero/Choose.lymx"))),
            pool.submit(check_case, checker, reporter("schedule"), "zero", ["zero/Choose.lymx"],
                        "client/Schedule.lymx", "zero.atZero", "client.replayFirst",
                        variants=(("saved", "client.savedFirst"), ("long", "client.longSaved")),
                        provider_root=HEURISTIC, client_root=HEURISTIC, inspect_client=check_schedule,
                        independent=(("planner", "planner/Schedule.lymx"), ("one", "one/Choose.lymx"))),
            pool.submit(check_case, checker, reporter("retry"), "one", ["one/Choose.lymx"],
                        "client/Budget.lymx", "one.atOne", "client.limitExecution",
                        provider_root=HEURISTIC, client_root=HEURISTIC, inspect_client=check_retry,
                        independent=(("planner", "planner/Schedule.lymx"), ("zero", "zero/Choose.lymx"),
                                     ("strategies", "strategies/Retry.lymx"))),
            pool.submit(check_case, checker, reporter("multiset"), "fixture.quotient",
                        ["fixture/quotient/Multiset.lymx"], "fixture/quotient/client/Swap.lymx",
                        "fixture.quotient.swapAdjacent", "fixture.quotient.client.useSwap",
                        provider_root=PACKAGES, client_root=PACKAGES, provider_control="fixture.quotient.cardOfList",
                        theorem_axiom="lym.quotient.quotSound"),
            pool.submit(check_case, checker, reporter("simplification"), "guard", ["guard/Fixed.lymx"],
                        "client/Simplify.lymx", "guard.fixed", "client.useBoth",
                        provider_root=SIMPLIFICATION, client_root=SIMPLIFICATION, inspect_client=check_simplification,
                        independent=(("strategy", "strategy/Simplify.lymx"), ("boxes", "boxes/Rules.lymx", "boxes.remove"))),
        ]
        for task in as_completed(tasks):
            task.result()
    results["complete"] = True
    save()


if __name__ == "__main__":
    main()
