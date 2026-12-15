"""Cold-check, publish and execute the separately compiled hybrid computation customers."""

import argparse
import hashlib
import json
import os
import re
from pathlib import Path
import shutil
import tempfile
import time

from cold_check import CASE_SECONDS, source_project, timed_process


REPOSITORY = Path(__file__).resolve().parents[3]
EXAMPLES = REPOSITORY / "examples/program-contracts"
FIXTURES = REPOSITORY / "tests/fixtures/program-contracts"


def sources(directory):
    return {path.relative_to(directory.parent): path for path in sorted(directory.rglob("*"))
            if path.suffix in {".lym", ".lymx"}}


def sha256(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def verify(compiler, runtime, work, case, provider_files, client_files, entries, *, maintenance=None, proofs=None,
           rejections=False, proof_package=None):
    deadline = time.monotonic() + CASE_SECONDS
    directory = work / case
    provider, client = directory / "provider", directory / "client"
    source_project(provider, provider_files)
    source_project(client, client_files)
    interface, implementation = directory / "provider.lymi", directory / "provider.jar"

    def run(label, command, home, expected_exit=0):
        home.mkdir(exist_ok=True)
        env = os.environ.copy()
        env["JAVA_OPTS"] = f'{env.get("JAVA_OPTS", "")} -Xmx512m -Duser.home="{home}"'
        result = timed_process(case + " " + label, list(map(str, command)), cwd=directory, env=env,
                               limit=max(0, deadline - time.monotonic()))
        (directory / (label + ".log")).write_text(result.stdout + result.stderr)
        if result.returncode != expected_exit:
            raise SystemExit(result.stderr + result.stdout)
        return result.stdout

    def replay(root, certificates, project, files, library):
        label = root.rsplit(".", 1)[-1] + "-replay"
        inputs = [project / "src" / path for path in files]
        result = run(label, [maintenance, "replay", root, "--dependencies", "--source-root",
                             project / "src", *library, *inputs], directory / (label + "-home"))
        # Effect certificates are children of the exact replayed function. Named theorems keep their names.
        if any(name.startswith(root + ".$") for name in certificates):
            identities = [line.removeprefix("identity=") for line in result.splitlines() if line.startswith("identity=")]
            if len(identities) != 1 or not re.fullmatch(re.escape(root) + r"\$overload[0-9a-f]{64}", identities[0]):
                raise SystemExit(f"{root} proof replay has inconsistent declaration identities: {identities}")
            certificates = [identities[0] + name.removeprefix(root) for name in certificates]
        expected = {"replayed " + root, "axioms=[]"} | {"certificate " + name for name in certificates}
        missing = expected.difference(result.splitlines())
        if missing:
            raise SystemExit(f"{root} proof replay is missing {sorted(missing)}")

    published = json.loads(run("publish", [compiler, "publish-jvm", "--cold", "--timings", "--json",
                               "--project", provider, "--interface", interface, "--jar", implementation], directory / "publisher-home"))
    if not published["passed"] or published["trustSummary"]["entries"]:
        raise SystemExit(f"{case} provider failed checking: {published}")
    logic, jvm = sha256(interface), sha256(implementation)
    if (logic, jvm) != (published["interfaceSha256"], published["sha256"]):
        raise SystemExit(f"{case} publication digest changed")
    shutil.rmtree(provider / "src")
    home = directory / "customer-home"
    library = ["--library", interface, logic]
    publications = {logic}
    if proof_package:
        author_files, author_theorems = proof_package
        author = directory / "proof-author"
        source_project(author, author_files)
        if maintenance is not None:
            for name in author_theorems:
                replay(name, [name], author, author_files, library)
        signed = directory / "proofs.lymi"
        output = run("publish-proofs", [compiler, "publish", "--cold", "--project", author,
                                        "--output", signed, *library], directory / "proof-publisher-home")
        digest = sha256(signed)
        if "sha256=" + digest not in output.splitlines():
            raise SystemExit(f"{case} proof publication digest changed")
        shutil.rmtree(author / "src")
        if rejections:
            unproved = json.loads(run("missing-proof-package", [compiler, "check", "--cold", "--json",
                                       "--project", client, *library], directory / "missing-proof-home", 1))
            imports = {f"unresolved import '{name.rsplit('.', 1)[0]}.*'" for name in author_theorems}
            if unproved["passed"] or not any(
                error["severity"] == "error" and error["code"] == "check.input" and
                any(error["message"].endswith(missing) for missing in imports)
                for error in unproved["diagnostics"]
            ):
                raise SystemExit(f"{case} missing proof package: {unproved['diagnostics']}")
        library.extend(["--library", signed, digest])
        publications.add(digest)
    restored = json.loads(run("customer-check", [compiler, "check", "--cold", "--timings", "--json", "--project",
                              client, *library], home))
    if (not restored["passed"] or restored["trustSummary"]["entries"] or
            {item["sha256"] for item in restored["trustedInterfacePublications"]} != publications):
        raise SystemExit(f"{case} customer did not check against the published contracts: {restored}")
    inputs = [client / "src" / path for path in client_files]
    if maintenance is not None:
        for root, certificates in (proofs or {}).items():
            replay(root, certificates, client, client_files, library)
    for entry, expected in entries.items():
        target = entry.rsplit(".", 1)[-1]
        receipt, executable = directory / (target + ".link"), directory / (target + ".jar")
        run(target + "-compile", [compiler, "--cold", "--timings", "--main", entry, "--source-root", client / "src",
                                  *library, "--link-input", receipt, *inputs], home)
        run(target + "-link", [compiler, "link-jvm", receipt, sha256(receipt), "--jvm-library", implementation, jvm,
                               "--jar", executable, "--timings"], home)
        actual = run(target + "-execute", [runtime, executable], home).strip()
        if actual.removeprefix("result: ").replace(" ", "") != expected:
            raise SystemExit(f"{entry} returned {actual}, expected {expected}")
        print(actual, flush=True)
    if rejections:
        from check_rejections import check_rejections
        check_rejections(compiler, directory, case, provider_files, client_files, library)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("compiler", type=Path)
    parser.add_argument("runtime", type=Path)
    parser.add_argument("--case", choices=["transactions", "containers", "ring", "universe-factory", "ranked-reply",
                                          "dependent-generator", "bound-slot", "proof-package", "replacement", "once"],
                        action="append", required=True)
    parser.add_argument("--output", type=Path, required=True)
    parser.add_argument("--maintenance", type=Path, help="independently replay the customer's named proofs")
    parser.add_argument("--rejections", action="store_true", help="cold-check each rejected variant in a fresh project")
    args = parser.parse_args()
    compiler, runtime = args.compiler.resolve(strict=True), args.runtime.resolve(strict=True)
    maintenance = args.maintenance.resolve(strict=True) if args.maintenance else None
    args.output.mkdir(parents=True, exist_ok=True)
    work = Path(tempfile.mkdtemp(prefix="published-", dir=args.output.resolve()))
    print(work, flush=True)
    for case in dict.fromkeys(args.case):
        if case == "transactions":
            verify(compiler, runtime, work, case,
                   {"transactions/Transactions.lym": EXAMPLES / "transactions/transactions/Transactions.lym"},
                   {"transactionclient/TransactionClient.lym": EXAMPLES / "transactions/transactionclient/TransactionClient.lym"},
                   {"transactionclient.outcomes": "((false,(14,12)),((true,(19,7)),(true,(14,7))))",
                    "transactionclient.admissions": "(((0,(13,(0,26))),(1,(13,(19,7)))),((1,(13,(19,7))),(2,(13,(14,7)))))"},
                   maintenance=maintenance, rejections=args.rejections, proofs={"transactionclient.forward": [
                       "transactionclient.forward.$normalExits", "transactionclient.forward.$dataAccess",
                       "transactionclient.forward.$termination", "transactionclient.forward.$heapPost$0",
                       "transactionclient.forward.$heapPost$1"]})
        elif case == "replacement":
            source = EXAMPLES / "replacement"
            verify(compiler, runtime, work, case, sources(source / "cells"), sources(source / "use"),
                   {"use.main": "[[1,0,0],[1,2,2],[0,2,2],[1,3,3],[1,3,3],[0,3,3]]"},
                   maintenance=maintenance, rejections=args.rejections,
                   proofs={"use.relay": ["use.relay.$dataAccess", "use.relay.$termination",
                                         "use.relay.$heapPost$0", "use.relay.$heapPost$1", "use.relay.$heapPost$2"]})
        elif case == "once":
            source = EXAMPLES / "composition"
            verify(compiler, runtime, work, case, sources(source / "actions"), sources(source / "consumer"),
                   {"consumer.main": "[[6,6,7,7],[1,6,7,7]]"}, maintenance=maintenance, rejections=args.rejections,
                   proofs={"consumer.call": ["consumer.call.$dataAccess", "consumer.call.$termination",
                                             "consumer.call.$heapPost$0", "consumer.call.$heapPost$1",
                                             "consumer.call.$heapPost$2"]})
        elif case == "containers":
            source = EXAMPLES / "containers"
            client = sources(source / "containerclient")
            client.update(sources(FIXTURES / "containers/containerclient"))
            verify(compiler, runtime, work, case, sources(source / "containerlib"), client,
                   {"containerclient.run": "(1,(false,true))"}, maintenance=maintenance, rejections=args.rejections,
                   proofs={"containerclient.publish": ["containerclient.publish.$termination",
                                                      "containerclient.publish.$heapPost$0"]})
        elif case == "ring":
            source = EXAMPLES / "ring"
            verify(compiler, runtime, work, case, sources(source / "ringmodel") | sources(source / "rings"),
                   sources(source / "ringclient"), {"ringclient.main": "true"}, maintenance=maintenance, rejections=args.rejections,
                   proofs={"ringclient.eliminateInsertion": ["ringclient.eliminateInsertion"],
                           "ringclient.spareSurvives": ["ringclient.spareSurvives"]})
        elif case == "universe-factory":
            verify(compiler, runtime, work, case, {"upoly/UniverseFactory.lym": EXAMPLES / "universe-factory/upoly/UniverseFactory.lym"},
                   {"higherclient/Client.lym": EXAMPLES / "universe-factory/higherclient/UniverseFactoryClient.lym"},
                   {"higherclient.compare": "(11,29)"}, maintenance=maintenance, rejections=args.rejections,
                   proofs={"higherclient.compare": ["higherclient.compare.$normalExits"]})
        elif case == "ranked-reply":
            verify(compiler, runtime, work, case, {"rankedcapture/RankedCaptureReply.lym": EXAMPLES / "ranked-reply/rankedcapture/RankedCaptureReply.lym"},
                   {"rankclient/Client.lym": EXAMPLES / "ranked-reply/rankclient/RankedCaptureReplyClient.lym"},
                   {"rankclient.sample": "(29,7)"}, maintenance=maintenance, rejections=args.rejections,
                   proofs={"rankclient.receive": ["rankclient.receive.$normalExits", "rankclient.receive.$valuePost$0"]})
        elif case == "dependent-generator":
            verify(compiler, runtime, work, case, {"dependentgenerator/DependentGenerator.lym": EXAMPLES / "dependent-generator/dependentgenerator/DependentGenerator.lym"},
                   {"generatorclient/Client.lym": EXAMPLES / "dependent-generator/generatorclient/DependentGeneratorClient.lym",
                    "generatorclient/Boundaries.lym": FIXTURES / "surface/client/GeneratorBoundaries.lym"},
                   {"generatorclient.sample": "(Vec.cons(17,Vec.cons(17,Vec.cons(17,Vec.nil))),4)",
                    "generatorclient.boundaries": "((Vec.nil,1),(Vec.cons(true,Vec.cons(true,Vec.nil)),3))"},
                   maintenance=maintenance, rejections=args.rejections,
                   proofs={"generatorclient.forward": ["generatorclient.forward.$normalExits"]})
        elif case == "bound-slot":
            source = EXAMPLES / "bound-slot"
            verify(compiler, runtime, work, case, {"virtualcontainer/BoundSlot.lym": source / "virtualcontainer/BoundSlot.lym"},
                   {"scoped/Client.lym": source / "scoped/BoundSlotClient.lym"},
                   {"scoped.guarded": "[19,19,1,27,4]", "scoped.slots": "([23,3,23,11,7],(19,1))"},
                   maintenance=maintenance, rejections=args.rejections,
                   proofs={"scoped.relay": ["scoped.relay.$normalExits", "scoped.relay.$dataAccess", "scoped.relay.$valuePost$0"]})
        elif case == "proof-package":
            source = EXAMPLES / "user-proofs"
            verify(compiler, runtime, work, case,
                   {"act/Meter.lym": source / "provider/act/Meter.lym", "act/Entries.lymx": source / "provider/act/Entries.lymx"},
                   sources(source / "client/thirdparty"), {"thirdparty.observe": "((29,29),(29,0))"},
                   proof_package=(sources(source / "proof-author/laws"), ("laws.sameReceiver", "laws.issuedRowsSurviveUpdate")),
                   maintenance=maintenance, proofs={"thirdparty.sameEntryAndGrowth": ["thirdparty.sameEntryAndGrowth"]},
                   rejections=args.rejections)


if __name__ == "__main__":
    main()
