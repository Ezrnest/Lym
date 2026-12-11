"""Compare one kernel or compiler workload per invocation, using installed toolchains."""
import argparse
import csv
import hashlib
import json
import os
import platform
import shutil
import statistics
import subprocess
import tempfile
from collections import defaultdict
from pathlib import Path
from zipfile import ZipFile

HERE = Path(__file__).resolve().parent
JVM_FLAGS = ["--enable-preview", "-Xmx512m"]
KOTLIN_COMPILER = "org.jetbrains.kotlin.cli.jvm.K2JVMCompiler"
KERNEL_ORDER = ("Lym", "Lean", "Lean", "Lym", "Lym", "Lean")
FLOW_ORDER = ("Baseline", "Candidate", "Candidate", "Baseline")


def arguments():
    parser = argparse.ArgumentParser(description=__doc__)
    groups = parser.add_subparsers(dest="group", required=True)
    for name, description in [
        ("kernel", "Lym and Lean binder, conversion, WHNF and alias queries"),
        ("induction", "Lym and Lean registration of an inductively proved theorem"),
        ("flow", "historical v0.42 compilation of two Lym entries"),
        ("local-proof", "historical v0.42 checking of a theorem with 24 local proofs"),
    ]:
        group = groups.add_parser(name, help=description, description=description)
        group.add_argument("--output", type=Path, required=True, help="new or empty result directory")
        group.add_argument("--jdk-bin", type=Path, help="JDK 28 bin directory (default: java on PATH)")
        group.add_argument("--build-only", action="store_true", help="compile fixtures and record the environment, without sampling")
        if name in ("flow", "local-proof"):
            for arm in ("baseline", "candidate"):
                group.add_argument(f"--{arm}-install", type=Path, required=True, help="historical v0.42 installDist directory")
                group.add_argument(f"--{arm}-checkout", type=Path, required=True, help="matching Lym checkout or source archive")
        else:
            group.add_argument("--lym-install", type=Path, required=True, help="Lym JVM compiler installation directory")
            group.add_argument("--lean-bin", type=Path, required=True, help="Lean toolchain bin directory containing lean and leanc")
    return parser.parse_args()


def output(command, cwd=None):
    return subprocess.check_output(command, cwd=cwd, text=True).strip()


def sha256(path):
    with path.open("rb") as stream:
        return hashlib.file_digest(stream, "sha256").hexdigest()


def tree_digest(root):
    digest = hashlib.sha256()
    for path in sorted(p for p in root.rglob("*") if p.is_file()):
        digest.update(path.relative_to(root).as_posix().encode() + b"\0" + bytes.fromhex(sha256(path)))
    return digest.hexdigest()


def checkout_info(root):
    fixture_roots = ("tests/fixtures/language/packages", "tests/fixtures/language/src", "examples/fixtures/src")
    fixtures = next((path for path in fixture_roots if (root / path).is_dir()), None)
    if fixtures is None or not (root / "prelude").is_dir():
        raise SystemExit(f"Expected prelude/ and a test fixture source directory under {root}")
    info = {"path": str(root), "inputs": {d: tree_digest(root / d) for d in ("prelude", fixtures)}}
    if (root / ".git").exists():
        info["revision"] = output(["git", "rev-parse", "HEAD"], root)
        info["trackedChanges"] = output(["git", "status", "--porcelain", "--untracked-files=no"], root)
    return info, root / fixtures


def jar_with_class(jars, directory, name):
    entry = name.replace(".", "/") + ".class"
    matches = []
    for path in jars:
        with ZipFile(path) as jar:
            try:
                jar.getinfo(entry)
            except KeyError:
                continue
            matches.append(path)
    if len(matches) != 1:
        raise SystemExit(f"Expected exactly one JAR containing {name} under {directory}")
    return matches[0]


def build_lym(install, source, java, dest, *, historical_flow):
    install = install.resolve()
    directory = install / "lib"
    jars = sorted(directory.glob("*.jar"))
    compiler = jar_with_class(jars, directory, KOTLIN_COMPILER)
    options = ["-nowarn", "-no-reflect", "-no-stdlib", "-Xjvm-enable-preview", "-Xfull-value-classes",
               "-Xvalhalla-value-classes", "-jvm-target", "28"]
    launch_options = []
    if historical_flow:
        legacy = jar_with_class(jars, directory, "lymc.compiler.LymCompiler")
        options.append("-Xfriend-paths=" + str(legacy))
        launch_options.append("-Dlymc.home=" + str(install))
    else:
        jar_with_class(jars, directory, "lymc.core.LymKernel")
    cp = os.pathsep.join(map(str, jars))
    subprocess.run([java, *JVM_FLAGS, "-cp", cp, KOTLIN_COMPILER, *options, "-classpath", cp, "-d", dest, source], check=True)
    info = {"path": str(install), "toolchain": (install / "lym-toolchain.properties").read_text().strip(),
            "kotlinCompilerJar": compiler.name, "jars": {p.name: sha256(p) for p in jars},
            "fixtureSourceSHA256": sha256(source), "fixtureJarSHA256": sha256(dest)}
    command = [java, *JVM_FLAGS, *launch_options, "-cp", str(dest) + os.pathsep + cp, source.stem + "Kt"]
    return command, info


def build_lean(directory, source, work):
    directory = directory.resolve()
    lean = directory / "lean"
    c_source = work / (source.stem + ".c")
    binary = work / source.stem
    shutil.copyfile(source, work / source.name)
    subprocess.run([lean, "-c", c_source, source.name], cwd=work, check=True)
    subprocess.run([directory / "leanc", "-O3", "-o", binary, c_source], cwd=work, check=True)
    return [binary], {"bin": str(directory), "version": output([lean, "--version"]), "optimization": "-O3",
                      "fixtureBinarySHA256": sha256(binary)}


KINDS = ("binders", "conversion", "whnf", "aliases")
DEPTHS = (16, 64, 128)
ROUNDS = range(8, 15)


def kernel_rows(lines, induction):
    expected = {("induction", variant, r) for variant in ("shared", "varied") for r in ROUNDS} if induction else {
        (kind, depth, r) for kind in KINDS for depth in DEPTHS for r in ROUNDS}
    rows = []
    if induction:
        # Both executables register the valid theorem and reject two independent invalid proofs.
        for message in ("VALID registered", "BAD_BASE rejected:", "BAD_STEP rejected:"):
            if not any(line.startswith(message) for line in lines):
                raise ValueError(f"Missing theorem validation: {message}")
        lines = [line for line in lines if line.startswith("sample,")]
    for row in csv.reader(lines):
        if induction:
            _, depth, batch, count, elapsed = row
            kind = "induction"
        else:
            kind, depth, batch, count, elapsed = row
            depth = int(depth)
        batch, count, elapsed = int(batch), int(count), int(elapsed)
        key = kind, depth, batch
        if key not in expected or count != 128 or elapsed <= 0:
            raise ValueError(f"Unexpected kernel sample: {row}")
        expected.remove(key)
        rows.append([kind, depth, batch, count, elapsed])
    if expected:
        raise ValueError(f"Missing kernel samples: {sorted(expected)}")
    return rows


def flow_rows(lines, group):
    reader = csv.DictReader(lines)
    if reader.fieldnames != ["stage", "round", "ns", "thread_bytes"]:
        raise ValueError(f"Unexpected flow header: {reader.fieldnames}")
    expected = {("source-check", r) for r in range(66)} if group == "local-proof" else (
        {("verify-generate", r) for r in range(30)} | {("bytecode", r) for r in range(8)})
    rows = []
    for row in reader:
        stage = row["stage"]
        batch, elapsed, allocated = (int(row[k]) for k in ("round", "ns", "thread_bytes"))
        if (stage, batch) not in expected or elapsed <= 0 or allocated < 0:
            raise ValueError(f"Unexpected flow sample: {row}")
        expected.remove((stage, batch))
        rows.append([stage, batch, elapsed, allocated])
    if expected:
        raise ValueError(f"Missing flow samples: {sorted(expected)}")
    return rows


def per_process(rows, flow):
    values = defaultdict(list)
    if flow:
        for stage, batch, elapsed, allocated in rows:
            if stage == "source-check":
                if 0 < batch <= 40:
                    continue
                phase = "first-check" if batch == 0 else "warm"
            elif batch < 2:
                phase = ("first-entry", "second-entry")[batch]
            elif stage == "bytecode" or batch >= 10:
                phase = "warm"
            else:
                continue
            values[stage, phase, "ms/compilation"].append(elapsed / 1e6)
            values[stage, phase, "thread bytes/compilation"].append(allocated)
    else:
        for kind, depth, _, count, elapsed in rows:
            values[kind, depth, "us/theorem" if kind == "induction" else "us/query"].append(elapsed / count / 1000)
    return {key: statistics.median(observations) for key, observations in values.items()}


def measure(args, commands, order, cwd):
    flow = args.group in ("flow", "local-proof")
    medians = defaultdict(lambda: defaultdict(list))
    fields = ["stage", "round", "ns", "thread_bytes"] if flow else ["workload", "depth", "round", "queries", "elapsed_ns"]
    with (args.output / "samples.csv").open("x", newline="") as out:
        writer = csv.writer(out)
        writer.writerow(["leg", "toolchain", *fields])
        for leg, label in enumerate(order, 1):
            print(f"{leg}/{len(order)} {label}", flush=True)
            lines = output(commands[label], cwd[label]).splitlines()
            rows = flow_rows(lines, args.group) if flow else kernel_rows(lines, args.group == "induction")
            writer.writerows([leg, label, *row] for row in rows)
            out.flush()
            for key, median in per_process(rows, flow).items():
                medians[key][label].append(median)
    numerator, denominator = ("Candidate", "Baseline") if flow else ("Lym", "Lean")
    with (args.output / "summary.csv").open("x", newline="") as out:
        writer = csv.writer(out)
        writer.writerow(["workload", "phase" if flow else "depth", "unit", numerator, denominator,
                         numerator + "_over_" + denominator, numerator + "_process_medians", denominator + "_process_medians"])
        for key, by_toolchain in medians.items():
            left, right = by_toolchain[numerator], by_toolchain[denominator]
            a, b = statistics.median(left), statistics.median(right)
            writer.writerow([*key, a, b, a / b if b else "", json.dumps(left), json.dumps(right)])


def main():
    args = arguments()
    args.output = args.output.resolve()
    args.output.mkdir(parents=True, exist_ok=True)
    if any(args.output.iterdir()):
        raise SystemExit(f"Result directory must be empty: {args.output}")
    java = args.jdk_bin.resolve() / "java" if args.jdk_bin else shutil.which("java")
    if not java:
        raise SystemExit("Supply --jdk-bin or place java on PATH")
    flow = args.group in ("flow", "local-proof")
    fixture = {"flow": "Flow", "local-proof": "LocalProof", "kernel": "KernelBench", "induction": "OrderProof"}[args.group]
    sources = [HERE / (fixture + ".kt")]
    if args.group == "local-proof":
        sources.append(HERE / (fixture + ".lym"))
    elif not flow:
        sources.append(HERE / (fixture + ".lean"))
    order = FLOW_ORDER if flow else KERNEL_ORDER
    manifest = {"group": args.group, "buildOnly": args.build_only, "order": order, "platform": platform.platform(),
                "architecture": platform.machine(), "logicalCPUs": os.cpu_count(), "python": platform.python_version(),
                "java": str(java), "jdk": subprocess.check_output([java, "-version"], stderr=subprocess.STDOUT, text=True).strip(),
                "jvmFlags": JVM_FLAGS, "sources": {p.name: sha256(p) for p in [*sources, Path(__file__)]}, "toolchains": {}}
    with tempfile.TemporaryDirectory(prefix="lym-benchmark-") as tmp:
        work = Path(tmp)
        commands, cwd = {}, {}
        for label in dict.fromkeys(order):
            if flow:
                repo = getattr(args, label.lower() + "_checkout").resolve()
                checkout, fixture_root = checkout_info(repo)
            if label == "Lean":
                commands[label], info = build_lean(args.lean_bin, sources[1], work)
            else:
                install = getattr(args, label.lower() + "_install") if flow else args.lym_install
                fixture_source = sources[0]
                if flow:
                    revision_fixture = repo / "tools/benchmarks" / fixture_source.name
                    if revision_fixture.is_file():
                        fixture_source = revision_fixture
                commands[label], info = build_lym(install, fixture_source, java, work / (label + ".jar"), historical_flow=flow)
            cwd[label] = work
            if flow:
                info["checkout"] = checkout
                commands[label].extend([repo, fixture_root if args.group == "flow" else sources[1]])
                cwd[label] = repo
            elif args.group == "induction":
                commands[label].append("measure")
            manifest["toolchains"][label] = info
        (args.output / "manifest.json").write_text(json.dumps(manifest, indent=2) + "\n")
        if not args.build_only:
            measure(args, commands, order, cwd)


if __name__ == "__main__":
    main()
