"""Exercise the installed checker, JVM compiler and launcher in a fresh directory."""

import hashlib
import json
import os
import re
import shutil
import subprocess
import sys
import tempfile
import time
from pathlib import Path
from zipfile import BadZipFile, ZipFile


IDENTITY = """package installed
import lym.core.*
public fun identity<A: Type>(x: A): A #total #ensures { result == x } = x
public fun seven(): Nat #total #ensures { result == 7 } = identity(7)
public fun off(): Bool #total #ensures { result == false } = identity(false)
public fun pick(n: Nat): Nat #total = n
public fun pick(b: Bool): Bool #total = b
"""

CLIENT = """package client
import lym.core.*
import installed.*
public fun implementation(args: List<String>): Pair<Pair<Nat, Bool>, List<String>> #total = ((pick(seven()), pick(off())), args)
public fun both(args: List<String>): Pair<Pair<Nat, Bool>, List<String>> #total = implementation(args)
public theorem same(args: List<String>): both(args) == implementation(args) by proof { @exact(refl) }
"""

PRELUDE_ARITHMETIC = """package arithmetic
import lym.core.ArithmeticException
import lym.math.int.*
import lym.math.nat.*
public fun calculate(): List<Int> #total {
    val natA: Nat = 17
    val smaller: Nat = 3
    val a: Int = -7
    check { natDivisorNonzero(5) } by proof { @intro(impossible) when (impossible) {} }
    check { intDivisorNonzero(3) } by proof { @intro(impossible) when (impossible) {} }
    check { intDivisorNonzero(-3) } by proof { @intro(impossible) when (impossible) {} }
    return [natToInt(natA / 5), natToInt(natA % 5), a / 3, a % 3, a / -3, a % -3, natToInt(smaller - 5)]
}
"""

EXTENSION_VERSION = "0.1.0-fixture"
EXTENSION_PROVIDER = """package lym.acceptance
public fun selected(): Nat #total #ensures { result == 9 } = 9
"""
EXTENSION_CLIENT = """package app
import lym.acceptance.selected
public fun main(): Nat #total #ensures { result == 9 } = selected()
"""
EXTENSION_SOURCE_MANIFEST = "lym-stdlib.properties"
EXTENSION_DESCRIPTOR = "lym-stdlib-release.properties"
JVM_LIBRARY_RECEIPT = "META-INF/lym/jvm-library.properties"

OPT_IN_CLIENTS = {
    "lym.logic.choice.typeChoice": """
public theorem selected<P: Prop>(found: Nonempty<P>): P by proof { @exact(typeChoice<P>(found)) }
""",
    "lym.logic.classical.excludedMiddle": """
public theorem selected(p: Prop): Or<p, Not(p)> by proof { @exact(excludedMiddle(p)) }
""",
    "lym.logic.extensionality.propExt": """
public theorem selected(p: Prop, q: Prop, same: Iff<p, q>): p == q by proof { @exact(propExt(p, q, same)) }
""",
    "lym.logic.extensionality.function.funExt": """
public theorem selected(f: Nat -> Nat, g: Nat -> Nat, pointwise: (x: Nat) -> f(x) == g(x)): f == g by proof {
    @exact(funExt<Nat, { _: Nat -> Nat }>(f, g, pointwise))
}
""",
    "lym.quotient.quotSound": """
import lym.core.Quot
import lym.core.quotMk
public theorem selected(r: (Nat, Nat) -> Prop, a: Nat, b: Nat, related: r(a, b)):
    quotMk<Nat, r>(a) == quotMk<Nat, r>(b) by proof { @exact(quotSound<Nat, r>(a, b, related)) }
""",
}

PRELUDE_MANIFEST = "META-INF/lym-prelude-sources"
OPT_IN_MANIFEST = "META-INF/lym-opt-in-sources"
SOURCE_MANIFESTS = (PRELUDE_MANIFEST, OPT_IN_MANIFEST)
RETIRED_ENTRIES = {
    "lymc/cli/MainKt.class",
    "lymc/compiler/LymCompiler.class",
    "lymc/prelude/index.bin",
}
RETIRED_PACKAGES = (
    "lymc/compiler/artifact/", "lymc/compiler/module/", "lymc/expr/", "lymc/reference/", "lymc/source/",
)


def run(tool, arguments, directory, environment, rejection=None, *, timeout=30, metrics=None):
    start = time.monotonic()
    command = [str(Path(tool).resolve()), *arguments]
    if metrics is None:
        result = subprocess.run(command, cwd=directory, env=environment, text=True, capture_output=True, timeout=timeout)
    else:
        from proof_resources import measure
        result = measure(command, directory, environment, timeout, metrics)
    if rejection is not None:
        if result.returncode <= 0 or any(part not in result.stdout + result.stderr for part in rejection):
            raise RuntimeError(f"{Path(tool).name} did not reject {rejection} as expected\n"
                               f"{result.stdout}{result.stderr}")
    elif result.returncode:
        raise RuntimeError(f"{Path(tool).name} exited with status {result.returncode}\n{result.stdout}{result.stderr}")
    if rejection is None and result.stderr:
        sys.stderr.write(result.stderr)
    return result.stdout.splitlines(), time.monotonic() - start


def check_rejections(checker, inputs, issuer, environment, elapsed, changes):
    client = Path(inputs[-1])
    original = client.read_text()
    try:
        for label, good, bad, reasons in changes:
            if good not in original:
                raise RuntimeError(f"missing rejection case {label} in {client.name}")
            client.write_text(original.replace(good, bad, 1))
            _, elapsed[label] = run(checker, ["check", *inputs], issuer, environment, rejection=reasons)
    finally:
        client.write_text(original)


def maintenance_tool(checker):
    checker = Path(checker).resolve()
    return checker.parent.parent / "libexec" / f"lym-maintenance{checker.suffix}"


def check_distribution(tool, role, toolchain_manifest):
    installation = Path(tool).resolve().parent.parent
    if (installation / "lym-toolchain.properties").read_bytes() != toolchain_manifest:
        raise RuntimeError(f"{role} has a different toolchain identity in {installation}")
    libraries = installation / "lib"
    bundled_sources = {}
    for archive in libraries.glob("*.jar"):
        with ZipFile(archive) as jar:
            entries = jar.namelist()
            for entry in entries:
                if entry in RETIRED_ENTRIES or entry.startswith(RETIRED_PACKAGES):
                    raise RuntimeError(f"excluded toolchain entry {entry} in {archive}")
                if role == "checker" and entry.startswith(("lymc/backend/jvm/", "org/jetbrains/kotlin/cli/")):
                    raise RuntimeError(f"checker contains JVM compiler entry {entry} in {archive}")
            # Check every source against the manifests, including any test resources
            # accidentally copied outside the Prelude package tree.
            sources = [entry for entry in entries if entry.lower().endswith((".lym", ".lymx"))]
            replay = "META-INF/lym-prelude.replay"
            if sources or replay in entries or any(name in entries for name in SOURCE_MANIFESTS):
                if role == "launcher" or bundled_sources or any(entries.count(name) != 1 for name in SOURCE_MANIFESTS):
                    raise RuntimeError(f"unexpected Prelude sources or manifests in {archive}")
                if entries.count(replay) != 1 or jar.getinfo(replay).file_size <= 32:
                    raise RuntimeError(f"missing checked Prelude installation inputs in {archive}")
                bundled_sources = packaged_sources(jar, sources)
    if role != "launcher" and not bundled_sources:
        raise RuntimeError(f"{role} has no packaged Prelude source manifests")
    return bundled_sources


def packaged_sources(jar, entries):
    packages = {}
    listed = []
    for name in SOURCE_MANIFESTS:
        manifest = jar.read(name)
        paths = [line for line in manifest.decode("utf-8").splitlines() if line.strip()]
        if not paths:
            raise RuntimeError(f"empty manifest {name} in {jar.filename}")
        listed.extend(paths)
        packages[name] = hashlib.sha256(manifest).hexdigest(), {path: jar.read(path) for path in paths}
    if len(set(listed)) != len(listed) or sorted(listed) != sorted(entries):
        raise RuntimeError(f"packaged Prelude sources differ from the disjoint manifests in {jar.filename}")
    return packages


def prelude_source_digest(source):
    # The checker hashes exact UTF-16 code units, with the most significant byte first.
    return hashlib.sha256(source.decode("utf-8").encode("utf-16-be")).hexdigest()


def check_prelude_sources(packaged, source_root, manifest):
    digest, sources = packaged
    if hashlib.sha256(Path(manifest).read_bytes()).hexdigest() != digest:
        raise RuntimeError(f"installed Prelude manifest differs from {manifest}")
    root = Path(source_root).resolve(strict=True)
    for path, expected in sources.items():
        source = (root / path).resolve(strict=True)
        if not source.is_relative_to(root):
            raise RuntimeError(f"Prelude source {path} is outside the release source directory")
        if source.read_bytes() != expected:
            raise RuntimeError(f"installed Prelude source {path} differs from the release source")


def check_prelude_inventory(source_root, packaged, opt_in):
    root = Path(source_root).resolve(strict=True)
    sources = {path.relative_to(root).as_posix() for path in root.rglob("*")
               if path.is_file() and path.suffix.lower() in {".lym", ".lymx"}}
    constructive = set(packaged[1])
    trusted = set(opt_in[1])
    listed = constructive | trusted
    overlaps = constructive & trusted
    if overlaps or listed != sources:
        raise RuntimeError(f"Prelude source inventory mismatch\n  unlisted: {sorted(sources - listed)}\n"
                           f"  missing: {sorted(listed - sources)}\n  in both manifests: {sorted(overlaps)}")
    return {"constructive": len(constructive), "optIn": len(trusted)}


def check_prelude_report(report, packaged):
    digest, sources = packaged
    files = report["files"]
    if (
        report["schemaVersion"] != 2 or report["sourceRoot"] is not None or report["manifestSha256"] != digest
        or report["manifestSourceCount"] != len(sources) or len(files) != len(sources)
    ):
        raise RuntimeError("installed Prelude report does not identify the complete packaged manifest")
    checked = {}
    declaration_count = 0
    for file in files:
        path = file["source"]
        if path in checked or file["origin"] != path or file["package"] != path.rsplit("/", 1)[0].replace("/", "."):
            raise RuntimeError(f"invalid checked Prelude source identity {path}")
        checked[path] = file["sourceTextSha256"]
        names = set()
        for declaration in file["declarations"]:
            name = declaration["name"]
            if name in names:
                raise RuntimeError(f"duplicate Prelude declaration evidence for {name} in {path}")
            names.add(name)
            declaration_count += 1
            core = declaration["core"]
            if core is None:
                raise RuntimeError(f"bundled Prelude declaration {name} has no local checked Core evidence")
            if not core["name"] or not core["type"] or core["trustedAxioms"] != []:
                raise RuntimeError(f"invalid or trusted Core evidence for bundled Prelude declaration {name}")
            if core["kind"] not in {"checked_definition", "checked_theorem", "kernel_declaration"}:
                raise RuntimeError(f"bundled Prelude declaration {name} has no local checked Core evidence")
            if core["kind"] == "checked_theorem" and core["localProofAvailable"] is not True:
                raise RuntimeError(f"bundled Prelude theorem {name} has no locally checked proof")
    if checked != {path: prelude_source_digest(data) for path, data in sources.items()}:
        raise RuntimeError("accepted Prelude source identities differ from the installed archive")
    if (
        report["trustedAxioms"] != [] or report["declarationCount"] != declaration_count
        or report["coreEvidenceCount"] != declaration_count or declaration_count == 0
    ):
        raise RuntimeError("bundled Prelude evidence coverage or trust summary is inconsistent")
    return report["manifestSourceCount"], declaration_count


def receipt(output, key):
    prefix = f"{key}="
    values = [line.removeprefix(prefix) for line in output if line.startswith(prefix)]
    if len(values) != 1 or len(values[0]) != 64 or any(c not in "0123456789abcdef" for c in values[0]):
        raise RuntimeError(f"missing or invalid {key} in command output\n" + "\n".join(output))
    return values[0]


def properties(data):
    pairs = [line.split("=", 1) for line in data.decode("ascii").splitlines() if line and not line.startswith("#")]
    result = dict(pairs)
    if len(result) != len(pairs):
        raise RuntimeError("duplicate publication property")
    return result


def exported_functions(jvm, spelling, count):
    with ZipFile(jvm) as jar:
        fields = properties(jar.read(JVM_LIBRARY_RECEIPT))
    symbols = [value for key, value in fields.items() if re.fullmatch(r"export\.\d+\.symbol", key)
               and value.split("$overload", 1)[0] == spelling]
    if (len(symbols) != count or len(set(symbols)) != count or
            not all(re.fullmatch(re.escape(spelling) + r"\$overload[0-9a-f]{64}", name) for name in symbols)):
        raise RuntimeError(f"expected {count} distinct signed names for {spelling}, got {symbols}")
    return symbols


def publish_extension(compiler, publisher, release_source, publication, sources, version, environment, *, timeout=30):
    publication.mkdir()
    published, elapsed = run(compiler, [
        "publish-jvm", "--stdlib-source", str(release_source), "--interface", str(publication / "LymStdlib.lymlib"),
        "--jar", str(publication / "LymStdlib.jar"), *map(str, sources),
    ], publisher, environment, timeout=timeout)
    logical_digest = receipt(published, "interface-sha256")
    executable_digest = receipt(published, "sha256")
    descriptor = properties((publication / EXTENSION_DESCRIPTOR).read_bytes())
    if descriptor != {
        "name": "LymStdlib", "version": version, "interface": "LymStdlib.lymlib",
        "interface.sha256": logical_digest, "jvm": "LymStdlib.jar", "jvm.sha256": executable_digest,
    }:
        raise RuntimeError("published LymStdlib descriptor does not match the publication receipts")
    for role in ("interface", "jvm"):
        if hashlib.sha256((publication / descriptor[role]).read_bytes()).hexdigest() != descriptor[f"{role}.sha256"]:
            raise RuntimeError(f"published LymStdlib {role} does not match the release descriptor")
    with ZipFile(publication / descriptor["jvm"]) as jar:
        # The JVM library binds to the module interface identity, distinct from the archive's file digest.
        module_interface = receipt(jar.read(JVM_LIBRARY_RECEIPT).decode("ascii").splitlines(), "interface")
    return descriptor, module_interface, elapsed


def isolated_home(environment, home):
    home.mkdir()
    return {**environment, "JAVA_OPTS": f'{environment["JAVA_OPTS"]} "-Duser.home={home}"'}


def check_installed_extension(checker, compiler, launcher, directory, toolchain_home, environment, opt_in_packages):
    publisher = directory / "extension-publisher"
    publisher.mkdir()
    publisher_environment = isolated_home(environment, publisher / "state")
    source_release = publisher / "vendor"
    provider = source_release / "stdlib/lym/acceptance/Selected.lym"
    provider.parent.mkdir(parents=True)
    source_manifest = f"name=LymStdlib\nversion={EXTENSION_VERSION}\n"
    (source_release / EXTENSION_SOURCE_MANIFEST).write_text(source_manifest, encoding="utf-8")
    provider.write_text(EXTENSION_PROVIDER, encoding="utf-8")

    publication = directory / "published-extension"
    descriptor, module_interface, publish_time = publish_extension(
        compiler, publisher, source_release, publication, [provider], EXTENSION_VERSION, publisher_environment,
    )
    logical_digest = descriptor["interface.sha256"]
    selected, = exported_functions(publication / descriptor["jvm"], "lym.acceptance.selected", 1)
    alternate = directory / "alternate-extension"
    provider.write_text(EXTENSION_PROVIDER + "public fun extra(): Nat #total = 7\n"
                        "public fun selected(n: Nat): Nat #total = n\n", encoding="utf-8")
    alternate_descriptor, alternate_interface, alternate_time = publish_extension(
        compiler, publisher, source_release, alternate, [provider], EXTENSION_VERSION, publisher_environment,
    )
    if alternate_interface == module_interface:
        raise RuntimeError("alternate extension did not produce a different public interface")
    if selected not in exported_functions(alternate / alternate_descriptor["jvm"], "lym.acceptance.selected", 2):
        raise RuntimeError("adding an overload changed the original declaration identity")
    shutil.rmtree(publisher)

    releases = toolchain_home / "extensions/LymStdlib"
    releases.mkdir(parents=True)
    installed = publication.rename(releases / EXTENSION_VERSION)
    print(f"Installed LymStdlib {EXTENSION_VERSION} fixture published in {publish_time:.2f}s")

    client = directory / "extension-client"
    evidence = check_extension_client(checker, compiler, launcher, client, "src/app/Main.lym",
                                      EXTENSION_CLIENT.encode(), EXTENSION_VERSION, "result: 9", logical_digest,
                                      module_interface, environment, opt_in_packages)
    evidence.update({
        "version": EXTENSION_VERSION, "sourceKind": "fixture",
        "releaseManifestSha256": hashlib.sha256(source_manifest.encode()).hexdigest(),
        "providerSourceSha256": hashlib.sha256(EXTENSION_PROVIDER.encode()).hexdigest(),
        "interfaceSha256": logical_digest, "jvmSha256": descriptor["jvm.sha256"],
        "moduleInterfaceSha256": module_interface, "publishedDescriptor": descriptor,
        "rejections": check_extension_rejections(checker, compiler, client, installed, descriptor, alternate,
                                                  alternate_descriptor, selected, environment),
    })
    evidence["seconds"].update(publish=publish_time, publishAlternate=alternate_time)
    return evidence


def check_extension_client(checker, compiler, launcher, project, source_path, client, version, expected, logical_digest,
                           module_interface, environment, opt_in_packages):
    source = project / source_path
    source.parent.mkdir(parents=True)
    environment = isolated_home(environment, project / "state")
    source.write_bytes(client)
    (project / "lym.project").write_text(
        f'source "src"\nrun main "{source_path}" main\n'
        f'dependency stdlib LymStdlib "{version}"\n', encoding="utf-8",
    )
    checked, check_time = run(checker, ["check", "--project", str(project), "--json"], project, environment)
    report = json.loads("\n".join(checked))
    publications = report["trustedInterfacePublications"]
    if (
        report["schemaVersion"] != 2 or report["passed"] is not True or report["diagnostics"]
        or report["trustSummary"]["entries"] or len(publications) != 1
        or opt_in_packages.intersection(module["module"] for module in report["moduleChecks"])
        or publications != [{"module": "LymStdlib", "sha256": logical_digest, "interfaceSha256": module_interface}]
    ):
        raise RuntimeError(f"{project.name} did not select the published LymStdlib interface")
    _, compile_time = run(compiler, ["main"], project, environment)
    output, launch_time = run(launcher, ["main.jar"], project, environment)
    if [line for line in output if line.startswith("result: ")] != [expected]:
        raise RuntimeError(f"unexpected {project.name} launch output\n" + "\n".join(output))
    print(f"Installed LymStdlib {project.name} verified in {check_time:.2f}s check, "
          f"{compile_time:.2f}s compile and link, {launch_time:.2f}s launch")
    return {
        "result": expected, "clientSourceSha256": hashlib.sha256(client).hexdigest(), "check": report,
        "linkedJarSha256": hashlib.sha256((project / "main.jar").read_bytes()).hexdigest(),
        "seconds": {"check": check_time, "compileAndLink": compile_time, "launch": launch_time},
    }


def check_extension_rejections(checker, compiler, project, installed, descriptor, alternate, alternate_descriptor,
                               selected, environment):
    descriptor_file = installed / EXTENSION_DESCRIPTOR
    descriptor_data = descriptor_file.read_bytes()
    shutil.copyfile(alternate / alternate_descriptor["jvm"], installed / "alternate.jar")
    cases = (
        ("wrongVersion", checker, ["check", "--project", str(project), "--json"],
         {"version": "0.0.0"}, ("project.extension", "release identity does not match")),
        ("wrongInterfaceDigest", checker, ["check", "--project", str(project), "--json"],
         {"interface.sha256": "0" * 64}, ("SHA-256 does not match the requested publication",)),
        ("wrongJvmDigest", compiler, ["main"],
         {"jvm.sha256": "0" * 64}, ("JVM library", "SHA-256 does not match")),
        ("differentJvmPublication", compiler, ["main"],
         {"jvm": "alternate.jar", "jvm.sha256": alternate_descriptor["jvm.sha256"]},
         (f"public interface or ABI differs for '{selected}'",)),
    )
    evidence = {}
    try:
        for name, tool, arguments, changes, rejection in cases:
            altered = descriptor | changes
            descriptor_file.write_text("".join(f"{key}={value}\n" for key, value in altered.items()), encoding="ascii")
            _, elapsed = run(tool, arguments, project, environment, rejection)
            evidence[name] = {"expectedDiagnostic": " ".join(rejection), "seconds": elapsed}
    finally:
        descriptor_file.write_bytes(descriptor_data)
        (installed / "alternate.jar").unlink()
    print("Installed LymStdlib rejected the wrong version, interface digest, JVM digest and paired JVM publication")
    return evidence


def check_installed_opt_in(checker, directory, environment, opt_in_packages):
    tested_packages = {axiom.rsplit(".", 1)[0] for axiom in OPT_IN_CLIENTS}
    if tested_packages != opt_in_packages:
        raise RuntimeError("installed opt-in Prelude packages differ from the explicit import checks")
    reports = {}
    total = 0
    for axiom, client in OPT_IN_CLIENTS.items():
        source = directory / "OptIn.lymx"
        source.write_text(f"package installed.optin\nimport lym.logic.*\nimport {axiom}\n" + client, encoding="utf-8")
        checked, elapsed = run(checker, ["check", "--json", source.name], directory, environment)
        report = json.loads("\n".join(checked))
        reached = opt_in_packages.intersection(module["module"] for module in report["moduleChecks"])
        if (
            report["schemaVersion"] != 2 or report["passed"] is not True or report["diagnostics"]
            or report["trustSummary"]["entries"] != [{"kind": "axiom", "detail": axiom}]
            or reached != {axiom.rsplit(".", 1)[0]} or report["trustedInterfacePublications"]
        ):
            raise RuntimeError(f"installed checker did not select only the explicitly imported axiom {axiom}")
        print(f"Installed opt-in Prelude checked {axiom} in {elapsed:.2f}s")
        reports[axiom] = report
        total += elapsed
    return reports, total


def check_prelude_arithmetic(compiler, launcher, directory, environment):
    source = directory / "Arithmetic.lym"
    source.write_text(PRELUDE_ARITHMETIC, encoding="utf-8")
    _, compile_time = run(compiler, ["--main", "arithmetic.calculate", "--jar", "Arithmetic.jar", source.name],
                          directory, environment)
    output, launch_time = run(launcher, ["Arithmetic.jar"], directory, environment)
    expected = "result: [3, 2, -3, 2, 3, 2, 0]"
    if [line for line in output if line.startswith("result: ")] != [expected]:
        raise RuntimeError("unexpected installed Prelude arithmetic output\n" + "\n".join(output))
    print(f"Installed Prelude verified arithmetic in {compile_time:.2f}s compile and {launch_time:.2f}s launch")
    return {"result": expected, "compile": compile_time, "launch": launch_time}


def check_fresh_client(checker, inputs, project, environment):
    lines, elapsed = run(checker, ["check", "--work", "--json", *inputs], project, environment)
    report = json.loads("\n".join(lines))
    bundled = next(row for row in report["moduleChecks"] if row["module"] == "<prelude>")
    if not bundled["restored"] or bundled["elaborationAttempts"] != 0:
        raise RuntimeError(f"first installed check did not load the packaged Prelude: {bundled}")
    return report, elapsed


def check_formalization_client(checker, inputs, project, environment, module, digest):
    report, elapsed = check_fresh_client(checker, inputs, project, environment)
    publications = report["trustedInterfacePublications"]
    if (report["trustSummary"] != {"entries": [], "executionTargets": []} or len(publications) != 1
            or publications[0]["module"] != module or publications[0]["sha256"] != digest):
        raise RuntimeError(f"unexpected trust report for {module}: {report}")
    return {key: report[key] for key in ("trustSummary", "trustedInterfacePublications", "kernelRules")}, elapsed


def replay_formalization_proof(maintenance, target, inputs, project, environment, opaque=""):
    lines, elapsed = run(maintenance, ["replay", target, "--dependencies", *inputs], project, environment)
    for expected in (f"replayed {target}", f"certificate {target}", f"opaque=[{opaque}]", "axioms=[]"):
        if expected not in lines:
            raise RuntimeError(f"expected {expected!r} in replay output\n" + "\n".join(lines))
    return lines, elapsed


def publish_fold_library(compiler, project, provider_inputs, environment, interface, name, entries):
    jar, logic = project / f"{name}.jar", project / f"{name}.lymlib"
    selections = [arg for entry in entries for arg in ("--main", f"algebra.{entry}")]
    output, elapsed = run(compiler, [
        "publish-jvm", "--interface", str(logic), "--jar", str(jar), *selections, *provider_inputs,
    ], project, isolated_home(environment, project / f"{name}-state"))
    digest = receipt(output, "sha256")
    if (hashlib.sha256(jar.read_bytes()).hexdigest() != digest
            or receipt(output, "interface-sha256") != interface or receipt(output, "publication") != interface
            or hashlib.sha256(logic.read_bytes()).hexdigest() != interface):
        raise RuntimeError(f"JVM library {name} differs from the checked fold publication")
    logic.unlink()
    with ZipFile(jar) as archive:
        fields = properties(archive.read(JVM_LIBRARY_RECEIPT))
    symbols = sorted(value for key, value in fields.items() if re.fullmatch(r"export\.\d+\.symbol", key))
    if [symbol.split("$overload", 1)[0] for symbol in symbols] != sorted(f"algebra.{entry}" for entry in entries):
        raise RuntimeError(f"unexpected JVM entries for {name}: {symbols}")
    return {"sha256": digest, "entries": symbols}, elapsed


def execute_fold(compiler, launcher, project, inputs, environment, libraries, seconds):
    target = "customer.foldChoices"
    links, seconds["compile"] = run(compiler, ["--main", target, "--link-input", "Fold.link", *inputs],
                                    project, isolated_home(environment, project / "compile"))
    digest = receipt(links, "sha256")
    shutil.rmtree(project / "client")
    (project / "Formalization.lymlib").unlink()
    for name in ("AdditionOnly", "Both"):
        missing = name == "AdditionOnly"
        rejection = ["missing JVM implementation for 'algebra.NatMultiplication'"] if missing else None
        jar = project / f"{name}.jar"
        _, seconds["missingValue" if missing else "link"] = run(compiler, [
            "link-jvm", "Fold.link", digest, "--jvm-library", str(jar), libraries[name]["sha256"], "--jar", "Fold.jar",
        ], project, isolated_home(environment, project / f"link-{name}"), rejection=rejection)
        if missing and (project / "Fold.jar").exists():
            raise RuntimeError("linking with only one dictionary produced an executable")
        jar.unlink()
    output, seconds["launch"] = run(launcher, ["Fold.jar"], project, isolated_home(environment, project / "run"))
    expected = "result: (5, 6)"
    if [line for line in output if line.startswith("result: ")] != [expected]:
        raise RuntimeError("unexpected fold result\n" + "\n".join(output))
    return {"target": target, "libraries": libraries, "linkInputSha256": digest, "result": expected}


def check_published_fold_proof(checker, maintenance, compiler, launcher, directory, environment, fixtures):
    fixture = fixtures / "proofs/formalization"
    project = directory / "formalization"
    provider = project / "provider"
    consumer = project / "client"
    for package in ("algebra", "strategies"):
        shutil.copytree(fixture / "provider" / package, provider / package)
    client = consumer / "customer/Fold.lymx"
    client.parent.mkdir(parents=True)
    shutil.copy2(fixture / "client/customer/Fold.lymx", client)
    library = project / "Formalization.lymlib"
    provider_inputs = ["--module", "formalization", "--source-root", str(provider),
                       str(provider / "algebra/Monoid.lymx"), str(provider / "strategies/Apply.lymx")]
    proof, proof_time = replay_formalization_proof(
        maintenance, "algebra.monoidFoldAppend", provider_inputs, project, environment)
    published, publish_time = run(checker, [
        "publish", "--output", str(library), *provider_inputs,
    ], project, environment)
    digest = receipt(published, "sha256")
    libraries, jvm_times = {}, {}
    entries = ["monoidFold", "NatAddition"]
    for name, selections in (("AdditionOnly", entries), ("Both", [*entries, "NatMultiplication"])):
        libraries[name], jvm_times[f"publish{name}"] = publish_fold_library(
            compiler, project, provider_inputs, environment, digest, name, selections)
    shutil.rmtree(provider)

    inputs = ["--source-root", str(consumer), "--library", str(library), digest, str(client)]
    client_state = isolated_home(environment, project / "client-state")
    trust, check_time = check_formalization_client(checker, inputs, project, client_state, "formalization", digest)
    replay, replay_time = replay_formalization_proof(
        maintenance, "customer.explicitUniverse", inputs, project, client_state, "algebra.monoidFoldAppend")
    choices, choices_time = replay_formalization_proof(
        maintenance, "customer.selectedFoldResults", inputs, project, client_state)

    dictionary, dictionary_time = replay_formalization_proof(
        maintenance, "customer.abstractRightUnit", inputs, project, client_state)
    abstraction, abstraction_time = replay_formalization_proof(
        maintenance, "customer.everyRightUnit", inputs, project, client_state)
    grouped, grouped_time = replay_formalization_proof(
        maintenance, "customer.groupedAppend", inputs, project, client_state, "algebra.monoidFoldAppend")

    original = client.read_text(encoding="utf-8")
    explicit_tactic = "@applyTo.{0}<List<Nat>>(given, suffix)"
    rejection_times = {}
    for label, valid_call, bad_call, diagnostic in (
        ("wrongUniverseArity", explicit_tactic,
         "@applyTo.{0, 0}<List<Nat>>(given, suffix)", "wrong number of universe arguments"),
        ("wrongProofArgument", explicit_tactic, "@applyTo.{0}<List<Nat>>(given, true)", "type mismatch"),
        ("wrongDictionary", '@applyLaw(Nat, NatAddition, "rightUnit", x)',
         '@applyLaw(Nat, NatMultiplication, "rightUnit", x)', "different conclusion"),
        ("wrongCarrier", '@applyLaw(A, m, "rightUnit", x)', '@applyLaw(Nat, m, "rightUnit", x)', "different carrier"),
        ("unknownField", '@applyLaw(A, m, "rightUnit", x)', '@applyLaw(A, m, "absent", x)', "no visible law"),
        ("wrongBody", '@abstractLaw(m, "rightUnit")', '@abstractLaw(m, "leftUnit")', "does not establish this body"),
        ("noBinder", '@applyLaw(A, m, "rightUnit", x)', '@abstractLaw(m, "rightUnit")', "expected a binder"),
        ("noRules", "@fromGroup(foldRules)", "@solve()", "no local evidence or supplied rule"),
        ("ambiguousMonoid", "monoidFold(addition, values)", "monoidFold(values)", "ambiguous lexical context"),
        ("hiddenStrategyHelper", "import strategies.applyTo", "import strategies.planFor",
         "'planFor' is not exported by 'strategies'"),
    ):
        line = original.count("\n", 0, original.index(valid_call)) + 1
        client.write_text(original.replace(valid_call, bad_call, 1), encoding="utf-8")
        # Isolate each mutation without bypassing the installed Prelude with --cold.
        state = isolated_home(environment, project / f"{label}-state")
        _, rejection_times[label] = run(checker, ["check", *inputs], project, state,
                                        rejection=(f"{client.name}:{line}:", diagnostic))
    client.write_text(original, encoding="utf-8")
    jvm = execute_fold(compiler, launcher, project, inputs, environment, libraries, jvm_times)
    print(f"Installed checker verified published fold and generic tactics in "
          f"{publish_time:.2f}s publish, {check_time:.2f}s check, {replay_time:.2f}s replay, "
          f"{sum(jvm_times.values()):.2f}s JVM checks")
    return {
        "interfaceSha256": digest, "providerReplay": proof, "replay": replay, "selectedFoldResults": choices,
        "abstractRightUnit": dictionary, "everyRightUnit": abstraction, "groupedAppend": grouped, "jvm": jvm, **trust,
        "seconds": {"providerReplay": proof_time, "publish": publish_time, "check": check_time, "replay": replay_time,
                    "selectedFoldResults": choices_time, "abstractRightUnit": dictionary_time,
                    "everyRightUnit": abstraction_time, "groupedAppend": grouped_time, **rejection_times, **jvm_times},
    }


def check_nested_tree(checker, maintenance, directory, environment, fixtures):
    fixture = fixtures / "proofs/formalization"
    project = directory / "nested-tree"
    provider = project / "provider"
    client = project / "client"
    shutil.copytree(fixture / "provider/trees", provider / "trees")
    (client / "customer").mkdir(parents=True)
    consumer = client / "customer/TreeProofs.lymx"
    shutil.copy2(fixture / "client/customer/TreeProofs.lymx", consumer)
    source = provider / "trees/Tree.lymx"
    provider_inputs = ["--source-root", str(provider), str(source)]
    proof, proof_time = replay_formalization_proof(maintenance, "trees.mapSize", provider_inputs, project, environment)

    library = project / "Trees.lymlib"
    published, publish_time = run(checker, [
        "publish", "--module", "trees", "--output", str(library), *provider_inputs,
    ], project, environment)
    digest = receipt(published, "sha256")
    with source.open("a", encoding="utf-8") as file:
        file.write("""
private theorem wrongChild<A: Type u, B: Type v>(transform: A -> B, other: Tree<A>, child: Tree<A>,
    otherIH: treeSize(treeMap(transform, other)) == treeSize(other)):
    treeSize(treeMap(transform, child)) == treeSize(child) by proof { @exact(otherIH) }
""")
    state = isolated_home(environment, project / "wrong-child-state")
    _, rejection_time = run(checker, ["check", *provider_inputs], project, state,
                            rejection=(source.name, "type mismatch"))
    shutil.rmtree(provider)

    client_inputs = ["--source-root", str(client), "--library", str(library), digest, str(consumer)]
    client_state = isolated_home(environment, project / "client-state")
    trust, check_time = check_formalization_client(checker, client_inputs, project, client_state, "trees", digest)
    replay, replay_time = replay_formalization_proof(
        maintenance, "customer.preservedSize", client_inputs, project, client_state, "trees.mapSize")
    print(f"Installed checker verified nested tree induction, map and size in "
          f"{proof_time:.2f}s proof replay, {check_time:.2f}s client check, {replay_time:.2f}s client replay")
    return {
        "interfaceSha256": digest, "providerReplay": proof, "clientReplay": replay, **trust,
        "seconds": {"providerReplay": proof_time, "publish": publish_time, "wrongChild": rejection_time,
                    "check": check_time, "clientReplay": replay_time},
    }


def check_finite_sets(checker, compiler, launcher, directory, environment, fixtures):
    fixture = fixtures / "proofs/finite"
    project = directory / "finite-sets"
    base = project / "base/fixture/quotient"
    base.mkdir(parents=True)
    shutil.copy2(fixtures / "language/packages/fixture/quotient/Multiset.lymx", base)
    shutil.copytree(fixture / "finite", project / "provider/finite")
    shutil.copytree(fixture / "client", project / "customer/client")
    libraries, implementations = [], []
    receipts, seconds = {}, {}

    def publish(module, source_root, entries):
        interface, jar = f"{module}.lymlib", f"{module}.jar"
        sources = sorted((project / source_root).rglob("*.lymx"))
        args = ["publish-jvm", "--module", module, "--source-root", source_root, "--interface", interface, "--jar", jar]
        for entry in entries:
            args.extend(["--main", f"{module}.{entry}"])
        lines, seconds[module] = run(compiler, [*args, *libraries, *implementations, *map(str, sources)], project,
                                     isolated_home(environment, project / f"{module}-state"))
        logical, executable = receipt(lines, "interface-sha256"), receipt(lines, "sha256")
        for artifact, digest in ((interface, logical), (jar, executable)):
            if hashlib.sha256((project / artifact).read_bytes()).hexdigest() != digest:
                raise RuntimeError(f"publication receipt does not match {artifact}")
        if receipt(lines, "publication") != logical:
            raise RuntimeError(f"unexpected publication identity for {module}")
        receipts[module] = {"interfaceSha256": logical, "jvmSha256": executable}
        libraries.extend(["--library", interface, logical])
        implementations.extend(["--jvm-library", jar, executable])
        shutil.rmtree(project / source_root)

    publish("fixture.quotient", "base", ["ofList", "multisetAdd", "card"])
    publish("finite", "provider", ["insert", "size", "has"])
    shutil.copytree(fixture / "negative", project / "negative")
    _, seconds["choiceRejected"] = run(checker, [
        "check", *libraries, "--source-root", "negative", "negative/example/Choice.lymx",
    ], project, isolated_home(environment, project / "choice"), rejection=[
        "Choice.lymx:16:12:", "'typeChoice' is not a constructor, field access or checked total program call",
    ])
    shutil.rmtree(project / "negative")
    inputs = [*libraries, "--source-root", "customer", *map(str, sorted((project / "customer/client").glob("*.lymx")))]
    report, seconds["check"] = check_fresh_client(checker, inputs, project, isolated_home(environment, project / "check"))
    trust, publications = report["trustSummary"], report["trustedInterfacePublications"]
    expected_axioms = ["lym.logic.extensionality.propExt", "lym.quotient.quotSound"]
    if (trust != {"entries": [{"kind": "axiom", "detail": name} for name in expected_axioms], "executionTargets": []}
            or sorted((p["module"], p["sha256"]) for p in publications)
            != sorted((name, data["interfaceSha256"]) for name, data in receipts.items())):
        raise RuntimeError(f"unexpected finite set dependencies: {trust}, {publications}")
    exported, seconds["compile"] = run(compiler, ["--main", "client.results", "--link-input", "Sets.link", *inputs],
                                        project, isolated_home(environment, project / "compile"))
    shutil.rmtree(project / "customer")
    for module in receipts:
        (project / f"{module}.lymlib").unlink()
    link_digest = receipt(exported, "sha256")
    _, seconds["link"] = run(compiler, ["link-jvm", "Sets.link", link_digest, *implementations, "--jar", "Sets.jar"],
                             project, isolated_home(environment, project / "link"))
    for module in receipts:
        (project / f"{module}.jar").unlink()
    output, seconds["launch"] = run(launcher, ["Sets.jar"], project, isolated_home(environment, project / "run"))
    observations = "[(2, [true, true, false, false]), (3, [true, true, true, false]), (2, [true, true, false, false])]"
    expected = f"result: ({observations}, {observations})"
    if [line for line in output if line.startswith("result: ")] != [expected]:
        raise RuntimeError("unexpected finite set observations\n" + "\n".join(output))
    print(f"Installed finite set libraries verified membership and size in both orders in {sum(seconds.values()):.2f}s")
    return {"libraries": receipts, "trustSummary": trust, "trustedInterfacePublications": publications,
            "linkInputSha256": link_digest, "result": expected, "seconds": seconds}


def main(checker, compiler, launcher, toolchain_manifest, distribution_license,
         prelude_source_root, prelude_manifest, opt_in_manifest, destination, resources=None, *, prelude_only=False):
    destination = Path(destination)
    destination.unlink(missing_ok=True)
    manifest = Path(toolchain_manifest).read_bytes()
    license_bytes = Path(distribution_license).read_bytes()
    for role, tool in (("checker", checker), ("compiler", compiler), ("launcher", launcher)):
        installed_license = Path(tool).resolve().parent.parent / "LICENSE"
        if not installed_license.is_file() or installed_license.read_bytes() != license_bytes:
            raise RuntimeError(f"{role} is missing the matching LICENSE at {installed_license}")
    bundled_sources = check_distribution(checker, "checker", manifest)
    if bundled_sources != check_distribution(compiler, "compiler", manifest):
        raise RuntimeError("checker and compiler packages use different Prelude sources")
    packaged = bundled_sources[PRELUDE_MANIFEST]
    opt_in = bundled_sources[OPT_IN_MANIFEST]
    inventory = check_prelude_inventory(prelude_source_root, packaged, opt_in)
    check_prelude_sources(packaged, prelude_source_root, prelude_manifest)
    check_prelude_sources(opt_in, prelude_source_root, opt_in_manifest)
    check_distribution(launcher, "launcher", manifest)
    opt_in_packages = {path.rsplit("/", 1)[0].replace("/", ".") for path in opt_in[1]}
    with tempfile.TemporaryDirectory(prefix="lym-installed-toolchain-") as temporary:
        directory = Path(temporary)
        provider = directory / "Identity.lym"
        provider.write_text(IDENTITY, encoding="utf-8")
        smoke_home = directory / "state"
        smoke_home.mkdir()
        toolchain_home = directory / "installation"
        environment = os.environ.copy()
        environment["JAVA_OPTS"] = f'{environment.get("JAVA_OPTS", "")} "-Duser.home={smoke_home}" "-Dlymc.home={toolchain_home}"'

        maintenance = maintenance_tool(checker)
        evidence, prelude_time = run(maintenance, ["prelude", "--cold", "--json"], directory, environment)
        prelude = json.loads("\n".join(evidence))
        source_count, core_count = check_prelude_report(prelude, packaged)
        print(f"Installed Prelude checked {source_count} manifest sources in {prelude_time:.2f}s, "
              f"with Core evidence for all {core_count} indexed declarations")
        first_report, _ = check_fresh_client(checker, [provider.name], directory, environment)
        if first_report["trustSummary"]["entries"] or any(row["module"] in opt_in_packages for row in first_report["moduleChecks"]):
            raise RuntimeError("a client with no opt-in imports loaded trusted Prelude")
        trusted, trusted_time = check_installed_opt_in(checker, directory, environment, opt_in_packages)
        report = {
            "schemaVersion": 2, "prelude": prelude, "preludeSourceInventory": inventory,
            "optInPrelude": {"manifestSha256": opt_in[0], "checks": trusted},
            "preludeArithmetic": check_prelude_arithmetic(compiler, launcher, directory, environment),
            "seconds": {"prelude": prelude_time, "optIn": trusted_time},
        }
        destination.parent.mkdir(parents=True, exist_ok=True)
        if prelude_only:
            destination.write_text(json.dumps(report, ensure_ascii=True) + "\n", encoding="utf-8")
            return
        proof, proof_time = run(maintenance, ["replay", "installed.identity", "Identity.lym"], directory, environment)
        if "replayed installed.identity" not in proof or "axioms=[]" not in proof:
            raise RuntimeError("unexpected identity replay output\n" + "\n".join(proof))
        publication, publish_time = run(compiler, [
            "publish-jvm", "--interface", "Identity.lymlib", "--jar", "Identity.jar", provider.name,
        ], directory, environment)
        interface_digest = receipt(publication, "interface-sha256")
        library_digest = receipt(publication, "sha256")
        identity, = exported_functions(directory / "Identity.jar", "installed.identity", 1)
        if [line for line in proof if line.startswith("identity=")] != [f"identity={identity}"]:
            raise RuntimeError("source replay and JVM publication disagree on the declaration identity")
        picks = exported_functions(directory / "Identity.jar", "installed.pick", 2)
        provider.unlink()
        (directory / "Client.lym").write_text(CLIENT, encoding="utf-8")
        exported, export_time = run(compiler, [
            "--main", "client.both", "--convert-to", "client.implementation", "--conversion-proof", "client.same",
            "--library", "Identity.lymlib", interface_digest,
            "--link-input", "Client.link", "Client.lym",
        ], directory, environment)
        if "Execution conversion verified via client.same" not in exported:
            raise RuntimeError("installed compiler did not select the proven replacement\n" + "\n".join(exported))
        _, link_time = run(compiler, [
            "link-jvm", "Client.link", receipt(exported, "sha256"), "--jvm-library", "Identity.jar",
            library_digest, "--jar", "Client.jar",
        ], directory, environment)
        output, run_time = run(launcher, ["Client.jar", "--", "12", "", "--flag", "中文"], directory, environment)
        expected = 'result: ((7, false), ["12", "", "--flag", "中文"])'
        if [line for line in output if line.startswith("result: ")] != [expected]:
            raise RuntimeError("unexpected identity launch output\n" + "\n".join(output))
        print(
            f"Installed toolchain verified thin-interface compilation and arguments in {proof_time:.2f}s replay, "
            f"{publish_time:.2f}s publish, {export_time:.2f}s compile, {link_time:.2f}s link, {run_time:.2f}s launch"
        )
        extension = check_installed_extension(checker, compiler, launcher, directory, toolchain_home, environment,
                                              opt_in_packages)
        report["installedLymStdlib"] = extension
        report["ordinaryLibrary"] = {"interfaceSha256": interface_digest, "jvmSha256": library_digest, "result": expected,
                                     "replayedIdentity": identity, "overloadedEntries": picks}
        # Gradle stages only this suite's inputs. A direct invocation uses the repository layout.
        fixtures = (Path(resources) if resources else Path(__file__).resolve().parents[1] / "tests") / "fixtures"
        report["publishedFoldProof"] = check_published_fold_proof(checker, maintenance, compiler, launcher, directory, environment, fixtures)
        report["nestedTree"] = check_nested_tree(checker, maintenance, directory, environment, fixtures)
        report["finiteSets"] = check_finite_sets(checker, compiler, launcher, directory, environment, fixtures)
        report["seconds"].update(replay=proof_time, publish=publish_time, compile=export_time, link=link_time, launch=run_time)
        destination.write_text(json.dumps(report, ensure_ascii=True) + "\n", encoding="utf-8")


if __name__ == "__main__":
    try:
        arguments = sys.argv[1:]
        prelude_only = arguments[:1] == ["--prelude-only"]
        main(*(arguments[1:] if prelude_only else arguments), prelude_only=prelude_only)
    except (OSError, RuntimeError, BadZipFile, KeyError, TypeError, ValueError, subprocess.TimeoutExpired) as error:
        sys.exit(f"Installed toolchain check failed: {error}")
