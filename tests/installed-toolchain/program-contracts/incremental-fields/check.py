"""Check source-backed module recovery and actual JVM binding after an edit."""
import argparse
import json
import os
from pathlib import Path
import re
import shutil
import sys
import tempfile

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
from cold_check import timed_process


FIXTURES = Path(__file__).resolve().parents[3] / "fixtures/program-contracts/incremental-fields"
WORK = ("elaborationAttempts", "generatedContractConditions", "cachePublications")
RANGE_ERROR = re.compile(
    r"call to '(model\.child\$overload[0-9a-f]{64})': callee #modifies is not contained in the caller's entry #modifies range"
)


def verify(compiler, launcher, scratch):
    project = scratch / "source"
    shutil.copytree(FIXTURES, project)
    home = scratch / "home"
    home.mkdir()
    java_options = os.environ.get("JAVA_OPTS", "-Xmx512m")
    env = dict(os.environ, JAVA_OPTS=f'{java_options} "-Duser.home={home}"')

    def run(label, command, expected_exit=0):
        result = timed_process(label, command, cwd=project, env=env, limit=30)
        if result.returncode != expected_exit:
            raise SystemExit(f"{label}: expected exit {expected_exit}, got {result.returncode}\n{result.stderr}{result.stdout}")
        return result.stdout

    def check(label, provider_rebuilt, client_rebuilt):
        output = run(f"check {label}", [compiler, "check", "--work", "--json"])
        report = json.loads(output)
        modules = {module["module"]: module for module in report["moduleChecks"]}
        for name, rebuilt in (("model", provider_rebuilt), ("client", client_rebuilt)):
            row = modules[name]
            actual = tuple(row[key] for key in WORK)
            print(f"  {name}: elaboration={actual[0]}, VC={actual[1]}, publications={actual[2]}, "
                  f"proof groups={row['replayedProofGroups']}", flush=True)
            work_matches = (actual[0] > 0 and actual[1] > 0 and actual[2] == 1) if rebuilt else actual == (0, 0, 0)
            if not work_matches or row["artifactFallback"] is not None or row["restored"] == rebuilt:
                raise SystemExit(f"{label}: unexpected work for {name}, got {row}")

    def jvm(label, expected):
        jar = scratch / "application.jar"
        run(f"compile and link {label}", [compiler, "app", "--project", project, "--jar", jar])
        output = run(f"execute {label}", [launcher, jar]).strip()
        if output != f"result: {expected}":
            raise SystemExit(f"{label}: expected {expected}, got {output}")
        print(f"  {output}", flush=True)

    def rejects_at_call(label, child=None):
        for flags, mode in (([], "local recovery enabled"), (["--cold"], "cold")):
            output = run(f"reject {label} ({mode})", [compiler, "check", "--json", *flags], expected_exit=1)
            diagnostics = json.loads(output)["diagnostics"]
            targets = {target for diagnostic in diagnostics for target in RANGE_ERROR.findall(diagnostic["message"])}
            if len(targets) != 1 or (child is not None and child not in targets):
                raise SystemExit(f"{label} ({mode}): expected the range obligation at the child call, got {diagnostics}")
            child, = targets
        return child

    provider = project / "model/Model.lym"
    client = project / "client/Main.lym"
    model = provider.read_text()
    main = client.read_text()
    check("empty build cache", True, True)
    jvm("original", "[9, 5]")
    check("no edit", False, False)

    client.write_text(main.replace("[first.value, second.value]", "[second.value, first.value]"))
    check("client return order", False, True)
    jvm("client edit", "[5, 9]")

    client.write_text(main)
    extra_read = model.replace("head.next.value = 9", "val seen = head.next\n    head.next.value = 9")
    provider.write_text(extra_read)
    check("provider reads the permitted qualifier again", True, False)
    jvm("provider extra read", "[9, 5]")

    provider.write_text(extra_read.replace("head.next.value = 9", "head.next.value = 8"))
    check("provider writes another value with the same range", True, False)
    jvm("provider replacement", "[8, 5]")

    provider.write_text(model.replace("#modifies { head.next.value }", "#modifies *"))
    child = rejects_at_call("provider widens the contract")
    provider.write_text(model)
    client.write_text(main.replace("child(head)", "head.next = other\n    child(head)"))
    rejects_at_call("client rewires the qualifier", child)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("lymc", type=lambda path: Path(path).resolve(strict=True))
    parser.add_argument("--lym", type=lambda path: Path(path).resolve(strict=True), required=True)
    args = parser.parse_args()
    with tempfile.TemporaryDirectory(prefix="lym-incremental-fields-") as temporary:
        verify(args.lymc, args.lym, Path(temporary))
