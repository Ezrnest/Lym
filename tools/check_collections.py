"""Publish each collection, remove the provider, and compile an isolated client."""

import argparse
import hashlib
import json
import os
import shutil
import tempfile
import time
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path
from zipfile import ZipFile

from check_installed_toolchain import (
    EXTENSION_SOURCE_MANIFEST, JVM_LIBRARY_RECEIPT, isolated_home, properties, publish_extension, run,
)

ROOT = Path(__file__).resolve().parents[1]
EXAMPLES = ROOT / "examples/verified-collections"
TESTS = ROOT / "tests/installed-toolchain/collections"
# Full cold examples have a separate input budget from smoke checks.
FULL_INPUT_TIMEOUT = 180


def provider_path(name, root):
    file = "ArrayList.lym" if name == "array-list" else "Linked.lym"
    path, = root.glob("stdlib/**/" + file)
    return path


def check_representation(name, compiler, launcher, provider, directory, environment):
    """Compile the real implementation and private audit in one temporary source file."""
    fixture = TESTS / name / "Audit.lym"
    if not fixture.is_file():
        return
    root = directory / "white-box"
    source = root / "src/audit/Entry.lym"
    source.parent.mkdir(parents=True)
    package, body = provider.read_text(encoding="utf-8").split("\n", 1)
    if not package.startswith("package lym.collections."):
        raise RuntimeError(f"unexpected provider package {package}")
    for companion in provider.parent.glob("*.lymx"):
        declaration, definitions = companion.read_text(encoding="utf-8").split("\n", 1)
        if declaration != package:
            raise RuntimeError(f"unrelated package {declaration} next to {provider}")
        source.with_name(companion.name).write_text("package audit\n" + definitions, encoding="utf-8")
    source.write_text(
        "package audit\nimport lym.collections.array.*\nimport lym.math.nat.*\n"
        "import lym.math.nat.compare.*\nimport lym.math.nat.order.*\n"
        + body + "\n" + fixture.read_text(encoding="utf-8"), encoding="utf-8",
    )
    (root / "lym.project").write_text('source "src"\nrun main "src/audit/Entry.lym" audit\n', encoding="utf-8")
    jar = root / "audit.jar"
    env = isolated_home(environment, root / "state")
    _, compiled = run(compiler, ["main", "--project", str(root), "--jar", str(jar)], root, env)
    output, executed = run(launcher, [str(jar)], root, env)
    expected = (TESTS / name / "Audit.txt").read_text(encoding="utf-8").strip()
    if output != [expected]:
        raise RuntimeError(f"{name} representation checks expected {expected}, got {output}")
    print(f"{name} representation checks compiled in {compiled:.2f}s, ran in {executed:.2f}s ({expected})", flush=True)


def check_costs(name, library, compatible, launcher, directory, environment):
    """Probe a separate copy. The launcher and relinker use the exact original bytes."""
    output = directory / "probes"
    output.mkdir()
    runtime = launcher.resolve().parent.parent / "lib"
    classpath = os.pathsep.join(map(str, (output, library, runtime / "*")))

    def jdk(command):
        home = environment.get("JAVA_HOME")
        executable = command + (".exe" if os.name == "nt" else "")
        path = (Path(home) / "bin" / executable) if home else shutil.which(executable)
        if not path or not Path(path).is_file():
            raise RuntimeError(f"JDK 28 is required for {command}")
        return path

    _, compiled = run(jdk("javac"), [
        "--enable-preview", "--release", "28", "-d", str(output), "-cp", classpath,
        str(TESTS / "Meter.java"), str(TESTS / name / "Costs.java"),
    ], directory, environment)
    args = ["--enable-preview", "-Xmx512m", "-cp", classpath]
    _, instrumented = run(jdk("java"), args + ["audit.Meter", str(library), str(output)], directory, environment)
    counts, executed = run(jdk("java"), args + ["audit.Costs", str(library), str(compatible)], directory, environment)
    if not counts or any(not line.startswith(name + " n=") for line in counts):
        raise RuntimeError(f"unexpected {name} instruction counts {counts}")
    print(*counts, sep="\n", flush=True)
    print(f"{name} probe compiled in {compiled:.2f}s, transformed in {instrumented:.2f}s, "
          f"ran in {executed:.2f}s", flush=True)


def alternative(name, body):
    # The source of a private implementation may change while the interface stays fixed.
    if name == "array-list":
        # Keep the entire private contract too. Only change the loop and the
        # proof of its contribution to the same interval on the actual heap.
        start = body.index("    ghost val before = src.snapshot()", body.index("private fun copyPrefix"))
        end = body.index("\n}\n", start)
        original = body[start:end]
        revision = (TESTS / name / "ForwardBody.txt").read_text(encoding="utf-8").rstrip()
        body = body.replace("import lym.core.*", "import lym.core.*\nimport lym.math.nat.*")
    else:
        original = """        if (before(key,x.key)) { pos = x.left }
        else {
            if (before(x.key,key)) { pos = x.right }
            else { return pos }
        }"""
        revision = """        if (before(x.key,key)) { pos = x.right }
        else {
            if (before(key,x.key)) { pos = x.left }
            else { return pos }
        }"""
        # Also exchange the independent child stores of the right rotation.
        # The checked postconditions and the public descriptor must survive.
        stores = "    x.left = middle\n    y.right = Option.some<Node<K,V>>(x)"
        if body.count(stores) != 1:
            raise RuntimeError("tree rotation replacement no longer matches the implementation")
        body = body.replace(stores, "\n".join(reversed(stores.splitlines())))
    if body.count(original) != 1:
        raise RuntimeError(f"{name} private replacement no longer matches the implementation")
    return body.replace(original, revision)


def sources(root):
    return sorted(p for p in (root / "stdlib").rglob("*") if p.suffix in {".lym", ".lymx"})


def reject_invalid_law(name, compiler, directory, environment):
    # The linear variant still meets the minimum capacity. The tree with
    # a missing black leaf is still ordered. Each must fail its stronger law.
    if name == "array-list":
        reject_mutation(name, compiler, directory, environment, "Growth.lymx",
                        "val doubled = capacity + capacity", "val doubled = capacity + 1", 2, "type mismatch")
        reject_mutation(name, compiler, directory, environment, "ArrayList.lym",
                        "dst.setIndexed(j,v)", "dst.setIndexed(j,Option.none<A>)", 1, "establish the heap invariant")
    else:
        reject_mutation(name, compiler, directory, environment, "Shape.lymx",
                        "2,recolored(3)),1,false> by proof", "2,single(3)),1,false> by proof", 1, "type mismatch")
        reject_mutation(name, compiler, directory, environment, "Linked.lym",
                        "y.parent = x.parent", "y.parent = Option.none<Node<K,V>>", 2, "#ensures")
        reject_mutation(name, compiler, directory, environment, "Linked.lym",
                        "outer.red = false", "outer.red = true", 1, "#ensures")
        reject_mutation(name, compiler, directory, environment, "Ranked.lymx",
                        "case Bridge.merge(n,a,p) => Edit.down(p)", "case Bridge.merge(n,a,p) => Edit.stay(p)",
                        1, "type mismatch")
        reject_mutation(name, compiler, directory, environment, "Ranked.lymx",
                        "Bridge.merge(Page.three(l,x,m,y,r))", "Bridge.merge(Page.three(l,x,m,x,r))",
                        1, "type mismatch")
        reject_mutation(name, compiler, directory, environment, "Ranked.lymx",
                        "Shape.branch(true,unpack(l),x,unpack(m)),y,unpack(r))",
                        "Shape.branch(false,unpack(l),x,unpack(m)),y,unpack(r))", 1, "type mismatch")
        reject_mutation(name, compiler, directory, environment, "Ranked.lymx",
                        "plus(paid,pushes(r))", "paid", 1, "@rewrite pattern did not match the goal")
        reject_mutation(name, compiler, directory, environment, "TreeMap.lym",
                        "this.state = d.first", "this.state = this.state", 2, "#ensures")


def reject_mutation(name, compiler, directory, environment, file, old, new, matches, diagnostic):
    with tempfile.TemporaryDirectory(dir=directory) as work:
        publisher = Path(work)
        # Only the altered definition and its dependencies are needed for
        # rejection. The three successful publications use the full source.
        skip = {
            "Ranked.lymx": ["Linked.lym"],
            "TreeMap.lym": ["Linked.lym"],
            "Linked.lym": ["TreeMap.lym", "Ranked.lymx", "Shape.lymx"],
            "Shape.lymx": ["TreeMap.lym", "Ranked.lymx", "Linked.lym"],
        }
        source = shutil.copytree(EXAMPLES / name, publisher / "source",
                                 ignore=shutil.ignore_patterns(*skip.get(file, [])))
        law, = source.glob(f"stdlib/**/{file}")
        body = law.read_text(encoding="utf-8")
        if body.count(old) != matches:
            raise RuntimeError(f"proof fixture {file} changed")
        law.write_text(body.replace(old, new), encoding="utf-8")
        interface, jar = publisher / "bad.lymlib", publisher / "bad.jar"
        _, elapsed = run(compiler, [
            "publish-jvm", "--stdlib-source", str(source), "--interface", str(interface), "--jar", str(jar),
            *map(str, sources(source)),
        ], publisher, isolated_home(environment, publisher / "state"), rejection=[file, diagnostic])
        if interface.exists() or jar.exists():
            raise RuntimeError(f"invalid {file} left a public artifact")
        print(f"{name} rejected the altered law in {file} in {elapsed:.2f}s", flush=True)


def publish(name, compiler, directory, release, version, variant):
    with tempfile.TemporaryDirectory(dir=directory) as work:
        publisher = Path(work)
        home = publisher / "toolchain"
        home.mkdir()
        environment = {**os.environ, "JAVA_OPTS": f'{os.environ.get("JAVA_OPTS", "")} "-Dlymc.home={home}"'}
        source = shutil.copytree(EXAMPLES / name, publisher / "source")
        provider = provider_path(name, source)
        body = provider.read_text(encoding="utf-8")
        if variant == "compatible":
            provider.write_text(alternative(name, body), encoding="utf-8")
            if name == "tree-map":
                # Exercise the verified root as well as the linked implementation.
                primary = provider.with_name("TreeMap.lym")
                text = primary.read_text(encoding="utf-8")
                lookup = "queryIndex(this.state,k).isSome()"
                if text.count(lookup) != 1:
                    raise RuntimeError("tree membership replacement no longer matches the implementation")
                primary.write_text(text.replace(lookup, "this.get(k).isSome()"), encoding="utf-8")
        elif variant == "weaker":
            # ArrayView.length uses ArrayList.size internally. Weaken a
            # result guarantee that the independent client alone depends on.
            observation = "limit" if name == "array-list" else "length"
            law = "#ensures { result == old(this." + observation + ") }"
            targets = [provider] if name == "array-list" else [provider, provider.with_name("TreeMap.lym")]
            for target in targets:
                body = target.read_text(encoding="utf-8")
                if body.count(law) != 1:
                    raise RuntimeError(f"{target.name} missing result postcondition for {observation}")
                target.write_text(body.replace(law, "#ensures { result == result }"), encoding="utf-8")
        descriptor, identity, elapsed = publish_extension(
            compiler, publisher, source, release, sources(source), version,
            isolated_home(environment, publisher / "state"), timeout=FULL_INPUT_TIMEOUT,
        )
    print(f"{name} {variant} published in {elapsed:.2f}s (interface {identity})", flush=True)
    return descriptor, identity


def public_descriptors(jar):
    with ZipFile(jar) as archive:
        fields = properties(archive.read(JVM_LIBRARY_RECEIPT))
    return {value: fields[key.removesuffix("symbol") + "descriptor"]
            for key, value in fields.items() if key.endswith(".symbol") and key.startswith("export.")}


def client_classes(program, library):
    with ZipFile(program) as archive:
        included = [path for path in archive.namelist() if path.startswith("META-INF/lym/launch-libraries/")]
        if len(included) != 1 or archive.read(included[0]) != library.read_bytes():
            raise RuntimeError(f"linked program does not contain the selected {library}")
        classes = {path: archive.read(path) for path in archive.namelist() if path.endswith(".class")}
        if not classes:
            raise RuntimeError("no client bytecode")
        return classes


def execute(launcher, program, directory, environment, expected):
    output, elapsed = run(launcher, [str(program)], directory, environment)
    results = [line.removeprefix("result: ") for line in output if line.startswith("result: ")]
    if len(results) != 1 or json.loads(results[0]) != expected:
        raise RuntimeError(f"{program} expected {expected}, got {output}")
    return elapsed


def check_replacements(name, compiler, launcher, directory, environment, release, original, identity, program, expected, replacements):
    # This directory and its home contain only the executable artifacts. Reuse
    # the very same compiled client for both links, without its source or cache.
    work = directory / "link"
    work.mkdir()
    env = isolated_home(environment, work / "state")
    old = work / "original.jar"
    shutil.copyfile(program, old)
    common = ["link-jvm", str(old), hashlib.sha256(old.read_bytes()).hexdigest()]
    library = release / original["jvm"]
    classes = client_classes(old, library)
    descriptors = public_descriptors(library)
    if not descriptors:
        raise RuntimeError("no public JVM descriptors")
    for variant in ["compatible", "weaker"]:
        location = directory / variant
        descriptor, current = replacements[variant]
        revision = location / descriptor["jvm"]
        if public_descriptors(revision) != descriptors:
            raise RuntimeError(f"{name} {variant} unexpectedly changed a JVM descriptor")
        same = variant == "compatible"
        if (current == identity) != same or (descriptor["interface.sha256"] == original["interface.sha256"]) != same:
            raise RuntimeError(f"{name} {variant} has an unexpected logical interface identity")
        args = common + ["--jvm-library", str(revision), descriptor["jvm.sha256"]]
        if same:
            if descriptor["jvm.sha256"] == original["jvm.sha256"]:
                raise RuntimeError("the implementation did not change")
            # A matching logical identity does not authorize stale JVM bytes.
            run(compiler, args[:-1] + [original["jvm.sha256"]], work, env,
                rejection=["JVM library", "SHA-256 does not match"])
            run(compiler, ["link-jvm", str(old), "0" * 64, *args[len(common):]], work, env,
                rejection=["JVM link input", "SHA-256 does not match"])
            linked = work / "relinked.jar"
            _, elapsed = run(compiler, args + ["--jar", str(linked)], work, env)
            if classes != client_classes(linked, revision):
                raise RuntimeError("relinking changed client bytecode")
            executed = execute(launcher, linked, work, env, expected)
            print(f"{name} compatible relink in {elapsed:.2f}s, {len(classes)} unchanged classes, "
                  f"{len(expected)} cases in {executed:.2f}s", flush=True)
        else:
            _, elapsed = run(compiler, args, work, env, rejection=["public interface or ABI differs"])
            print(f"{name} rejected a weaker contract with matching JVM descriptors in {elapsed:.2f}s", flush=True)


def check_cache(name, compiler, directory, locations, original, identity):
    # The cache experiment mutates an installation. Give it its own copy
    # so it cannot change the inputs to the JVM build or the relink checks.
    work = directory / "cache"
    work.mkdir()
    home = work / "toolchain"
    env = {**os.environ, "JAVA_OPTS": f'{os.environ.get("JAVA_OPTS", "")} "-Dlymc.home={home}"'}
    consumer = isolated_home(env, work / "state")
    client = shutil.copytree(EXAMPLES / f"{name}-client", work / "consumer")
    # The full list client uses the capacity observation in its quota proof
    # before it needs it in a result postcondition. Exercise both failures.
    clients = [(client, ["could not establish #ensures"])]
    if name == "array-list":
        query = work / "capacity"
        (query / "src/app").mkdir(parents=True)
        shutil.copyfile(client / "lym.project", query / "lym.project")
        shutil.copyfile(TESTS / name / "Capacity.lym", query / "src/app/Main.lym")
        clients = [(client, ["reserveExtra", "could not establish #terminating: prove the heap assertion"]),
                   (query, ["capacityOfFresh", "could not establish #ensures"])]
    release = home / "extensions/LymStdlib" / original["version"]
    variants = {key: shutil.copytree(root, release if key == "original" else work / key)
                for key, root in locations.items()}

    def check(project):
        lines, elapsed = run(compiler, ["check", "--project", str(project), "--json"], project, consumer,
                             timeout=FULL_INPUT_TIMEOUT)
        report = json.loads("\n".join(lines))
        selected = [{"module": "LymStdlib", "sha256": original["interface.sha256"], "interfaceSha256": identity}]
        if (not report["passed"] or report["diagnostics"] or report["trustSummary"]["entries"]
                or report["trustedInterfacePublications"] != selected):
            raise RuntimeError(f"unexpected interface selection or trust in {name}")
        return elapsed

    # Same path, same dependency version, same user home and same client bytes.
    # Neither a stale result nor a JVM signature can supply the missing guarantee.
    primed = sum(check(project) for project, _ in clients)
    installed = release.with_name("original")
    release.rename(installed)
    try:
        variants["weaker"].rename(release)
        try:
            rejected = 0.0
            for project, reason in clients:
                _, elapsed = run(compiler, ["check", "--project", str(project)], project, consumer,
                                 rejection=reason, timeout=FULL_INPUT_TIMEOUT)
                rejected += elapsed
        finally:
            release.rename(variants["weaker"])
        variants["compatible"].rename(release)
        try:
            accepted = sum(check(project) for project, _ in clients)
        finally:
            release.rename(variants["compatible"])
    finally:
        installed.rename(release)
    print(f"{name} checked the original in {primed:.2f}s, cached project refused the weaker guarantee in {rejected:.2f}s, "
          f"rechecked the compatible publication in {accepted:.2f}s", flush=True)


def rejection_cases():
    reasons = {}
    for group in json.loads((TESTS / "Rejections.json").read_text(encoding="utf-8")):
        reason = group["reason"].strip()
        if not reason or not group["sources"]:
            raise ValueError(f"empty rejection group: {group}")
        for path in group["sources"]:
            if path in reasons:
                raise ValueError(f"duplicate rejection: {path}")
            reasons[path] = reason
    sources = {path.relative_to(TESTS).as_posix() for path in TESTS.glob("*/Rejected*.lym")}
    if sources != reasons.keys():
        raise ValueError(f"missing diagnostics: {sorted(sources - reasons.keys())}, "
                         f"missing sources: {sorted(reasons.keys() - sources)}")
    return [(TESTS / path, reasons[path]) for path in sorted(sources)]


def check_collection(name, compiler, launcher, directory, rejections):
    home = directory / "toolchain"
    env = {**os.environ, "JAVA_OPTS": f'{os.environ.get("JAVA_OPTS", "")} "-Dlymc.home={home}"'}
    version = properties((EXAMPLES / name / EXTENSION_SOURCE_MANIFEST).read_bytes())["version"]
    releases = home / "extensions/LymStdlib"
    releases.mkdir(parents=True)
    release = releases / version
    # Compile the private audit before starting the competing JVM compilers.
    # It checks the source directly and has its own 30-second limit.
    provider = provider_path(name, EXAMPLES / name)
    check_representation(name, compiler, launcher, provider, directory, env)
    # Publishers never see each other's source roots, release descriptors
    # or caches. Wait for all source directories to close before linking.
    with ThreadPoolExecutor(max_workers=3) as workers:
        locations = {"original": release, "compatible": directory / "compatible", "weaker": directory / "weaker"}
        jobs = {
            variant: workers.submit(publish, name, compiler, directory, destination, version, variant)
            for variant, destination in locations.items()
        }
        descriptor, identity = jobs.pop("original").result()
        replacements = {variant: job.result() for variant, job in jobs.items()}
        cache = workers.submit(check_cache, name, compiler, directory, locations, descriptor, identity)
        mutations = workers.submit(reject_invalid_law, name, compiler, directory, env)
        client = shutil.copytree(EXAMPLES / f"{name}-client", directory / "consumer")
        consumer = isolated_home(env, directory / "client-home")
        program = client / "main.jar"
        _, compiled = run(compiler, ["main", "--project", str(client), "--jar", str(program)], client, consumer,
                          timeout=FULL_INPUT_TIMEOUT)
        expected = json.loads((TESTS / name / "Expected.json").read_text(encoding="utf-8"))
        executed = execute(launcher, program, client, consumer, expected)
        print(f"{name} client compiled in {compiled:.2f}s and ran {len(expected)} cases in {executed:.2f}s", flush=True)
        mutations.result()

        compatible = locations["compatible"] / replacements["compatible"][0]["jvm"]
        check_costs(name, release / descriptor["jvm"], compatible, launcher, directory, env)
        check_replacements(name, compiler, launcher, directory, env, release, descriptor, identity,
                           program, expected, replacements)
        reject_clients(name, compiler, client, consumer, rejections)
        cache.result()


def reject_clients(name, compiler, client, consumer, rejections):
    # Reuse the JVM customer's project and cache for visibility and contract violations.
    for source, reason in rejections:
        shutil.copyfile(source, client / "src/app/Main.lym")
        _, rejected = run(compiler, ["check", "--project", str(client)], client, consumer, rejection=[reason])
        print(f"{name} {source.name} rejected in {rejected:.2f}s ({reason})", flush=True)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--compiler", type=Path, default=ROOT / "src/toolchain/build/install/lymc/bin/lymc")
    parser.add_argument("--launcher", type=Path, default=ROOT / "src/runtime-jvm/build/install/lym/bin/lym")
    collections = ("array-list", "tree-map")
    parser.add_argument("names", nargs="*", default=collections)
    args = parser.parse_args()
    cases = rejection_cases()
    for name in dict.fromkeys(args.names):
        if name not in collections:
            parser.error(f"unknown collection {name}")
        rejections = [(source, reason) for source, reason in cases if source.parent == TESTS / name]
        if not rejections:
            parser.error(f"no rejection cases for {name}")
        with tempfile.TemporaryDirectory(prefix=f"lym-{name}-") as work:
            start = time.monotonic()
            check_collection(name, args.compiler, args.launcher, Path(work), rejections)
            print(f"{name} elapsed {time.monotonic() - start:.2f}s", flush=True)


if __name__ == "__main__":
    main()
