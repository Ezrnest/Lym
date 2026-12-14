"""Check installed proof receipts and replay the evidence without any generation inputs."""

import argparse
import hashlib
import json
import os
import shutil
import tempfile
from concurrent.futures import ThreadPoolExecutor, as_completed
from pathlib import Path
from threading import Lock

from check_installed_toolchain import maintenance_tool, receipt, run
from check_tactic_traces import (check_grouped, check_indexed, check_polynomial, check_retry, check_schedule,
                                 check_search, check_simplification)


TESTS = Path(__file__).resolve().parents[1] / "tests"
FORMALIZATION = TESTS / "installed-toolchain/formalization"
HEURISTIC = TESTS / "installed-toolchain/heuristic"
SIMPLIFICATION = TESTS / "installed-toolchain/simplification"
INDEXED = TESTS / "installed-toolchain/indexed"
POLYNOMIAL = TESTS / "installed-toolchain/polynomial"
PACKAGES = TESTS / "fixtures/language/packages"


def isolated_environment(directory):
    home = directory / "state"
    home.mkdir()
    options = os.environ.get("JAVA_OPTS", "-Xmx512m")
    return {**os.environ, "JAVA_OPTS": f'{options} "-Duser.home={home}" "-Dlymc.home={directory / "installation"}"'}


def check_case(checker, record, module, sources, client, theorem, target, *, controls=(), check_mismatch=False,
               provider_root=FORMALIZATION / "provider", client_root=FORMALIZATION / "client",
               provider_control=None, theorem_axiom="", variants=(), independent=(), inspect_client=None,
               additional_proofs=()):
    maintenance = maintenance_tool(checker)
    elapsed = {}
    files = {}

    with tempfile.TemporaryDirectory(prefix="lym-evidence-") as temporary:
        receiver = Path(temporary)
        with tempfile.TemporaryDirectory(prefix="lym-issuer-") as staging:
            issuer = Path(staging)
            environment = isolated_environment(issuer)

            def copy(root, side, relative):
                path = issuer / side / relative
                path.parent.mkdir(parents=True, exist_ok=True)
                return str(shutil.copy2(root / relative, path))

            def export(name, inputs, publication=None):
                path = receiver / f"{name}.lymproof"
                pin = ["--publication", publication] if publication else []
                output, elapsed[name] = run(maintenance, [
                    "export-proof", name.split(".")[-1], "--output", str(path), *pin, *inputs,
                ], issuer, environment)
                digest = receipt(output, "sha256")
                owner = receipt(output, "publication")
                if f"exported proof {name}" not in output or publication and owner != publication:
                    raise RuntimeError(f"incorrect export identity for {name}: {output}")
                if digest != hashlib.sha256(path.read_bytes()).hexdigest():
                    raise RuntimeError(f"incorrect proof digest for {name}")
                files[name] = {"publication": owner, "sha256": digest, "bytes": path.stat().st_size}
                record(name, seconds=elapsed.copy(), attachments=files.copy())
                return [str(path), digest]

            libraries = []

            def publish(owner, paths, stage):
                library = issuer / f"{owner}.lymlib"
                inputs = ["--module", owner, "--source-root", str(issuer / "provider"),
                          *(copy(provider_root, "provider", source) for source in paths)]
                published, elapsed[stage] = run(checker, [
                    "publish", "--output", str(library), *inputs,
                ], issuer, environment)
                digest = receipt(published, "sha256")
                identity = receipt(published, "publication")
                if digest != hashlib.sha256(library.read_bytes()).hexdigest():
                    raise RuntimeError(f"incorrect published file digest for {owner}")
                libraries.extend(["--library", str(library), digest])
                fields = {"publication": identity, "sha256": digest}
                record(stage, seconds=elapsed.copy(), **(fields if stage == "publish" else {stage: fields}))
                return inputs, identity

            # Each package is published independently, without any of the other libraries on its search path.
            supplements = {}
            for other, source, *proofs in independent:
                other_inputs, identity = publish(other, [source], f"publish_{other}")
                for name in proofs:
                    supplements[name] = export(name, other_inputs, identity)
                shutil.rmtree(issuer / "provider")
            provider, publication = publish(module, sources, "publish")
            supplement = export(theorem, provider, publication)
            supplements[theorem] = supplement
            included = dict(additional_proofs)
            for name in included:
                supplements[name] = export(name, provider, publication)
            if provider_control:
                provider_computation = export(provider_control, provider, publication)
            if check_mismatch:
                wrong = ("1" if publication[0] == "0" else "0") + publication[1:]
                _, elapsed["wrongPublication"] = run(maintenance, [
                    "export-proof", theorem, "--output", supplement[0], "--publication", wrong, *provider,
                ], issuer, environment, rejection=[f"publication mismatch for '{theorem}'", publication, wrong])
                if hashlib.sha256(Path(supplement[0]).read_bytes()).hexdigest() != supplement[1]:
                    raise RuntimeError("rejected export replaced the existing proof")
                record("wrongPublication", rejectedMismatchedPublication=True, seconds=elapsed.copy())
            shutil.rmtree(issuer / "provider")
            clients = [client] if isinstance(client, str) else client
            inputs = ["--source-root", str(issuer / "client"), *libraries,
                      *(copy(client_root, "client", source) for source in clients)]
            if inspect_client:
                inspect_client(checker, inputs, issuer, environment, record)
            customer = export(target, inputs)
            customers = [(stage, name, export(name, inputs)) for stage, name in variants]
            computations = [(stage, name, export(name, inputs)) for stage, name in controls]

        # Only the independent digests and attachments survive. Each invocation gets a new JVM.
        environment = isolated_environment(receiver)
        rules = None

        def verify(stage, name, arguments, dependencies, required, *, actual="", reported=""):
            nonlocal rules
            lines, elapsed[stage] = run(maintenance, ["verify-proof", name, *arguments], receiver, environment)
            header = f"verified proof {name} publication={files[name]['publication']}"
            verified = f"verified=[{', '.join(sorted(required))}]"
            current = next((line for line in lines if line.startswith("kernelRules=[")), None)
            if not current or current == "kernelRules=[]" or rules is not None and current != rules:
                raise RuntimeError(f"inconsistent kernel rules for {name}")
            rules = current
            claims = [f"issuer {theorem} axioms=[{reported}]"] if reported else []
            opaque = f"opaque=[{', '.join(sorted(dependencies))}]"
            if (header not in lines or verified not in lines or opaque not in lines
                    or "opaqueDefinitions=[]" not in lines or f"axioms=[{actual}]" not in lines
                    or f"reportedAxioms=[{reported}]" not in lines or f"packageAxioms=[{theorem_axiom}]" not in lines
                    or [line for line in lines if line.startswith("issuer ")] != claims):
                raise RuntimeError(f"unexpected {stage} proof audit: {lines}")
            if theorem_axiom:
                path = [f"dependency {name} -> {theorem}"] if dependencies else (
                    [f"dependency {name} -> {theorem} -> {actual}"] if actual else [])
                if [line for line in lines if line.startswith("dependency ")] != path:
                    raise RuntimeError(f"unexpected {stage} dependency path: {lines}")
            pending = [f"opaque {dependency} publication={files[dependency]['publication']}"
                       for dependency in sorted(dependencies)]
            if [line for line in lines if line.startswith("opaque ")] != pending:
                raise RuntimeError(f"unmatched imported publications for {name}: {pending}")
            record(stage, seconds=elapsed.copy(), **{stage: lines})

        if provider_control:
            verify("computation", provider_control, [*provider_computation, "--complete"], (), {provider_control})
        for stage, name, proof in [("", target, customer), *customers]:
            verify(f"{stage}Only" if stage else "clientOnly", name, proof, supplements, {name}, reported=theorem_axiom)
            arguments = list(proof)
            required = {name}
            for dependency, evidence in supplements.items():
                arguments.extend(["--with-proof", *evidence])
                required.add(dependency)
                required.update(included.get(dependency, ()))
                pending = supplements.keys() - required
                if pending:
                    verify(f"{stage}After_{dependency}", name, arguments, pending, required)
            verify(f"{stage}WithProvider" if stage else "withProvider", name,
                   [*arguments, "--complete"], (), required, actual=theorem_axiom)
        for stage, name, proof in computations:
            verify(stage, name, [*proof, "--complete"], (), {name})


def polynomial_case(checker, record):
    # Each arithmetic step includes the same-publication lemmas used in its proof.
    shared = ("algebra.orderedSumSound", "algebra.evaluateSum")
    check_case(checker, record, "algebra",
               ["algebra/Ring.lymx", "algebra/SortedFold.lymx", "algebra/Polynomial.lymx", "algebra/Certificates.lymx"],
               ["client/Ring.lymx", "client/Natural.lymx", "client/Basic.lymx"],
               "algebra.agree", "client.automatedSquare",
               variants=(("natural", "client.naturalSquare"),),
               controls=(("sharedParents", "client.shared"), ("roundTrip", "client.roundTrip")),
               independent=(("strategy", "strategy/Ring.lymx"),),
               additional_proofs=(("algebra.normalizedAdd", shared),
                                  ("algebra.normalizedMul", (*shared, "algebra.evaluateExpansion"))),
               provider_root=POLYNOMIAL, client_root=POLYNOMIAL, inspect_client=check_polynomial)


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
            pool.submit(polynomial_case, checker, reporter("polynomial")),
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
