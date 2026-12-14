"""Publish each collection, remove the provider, and compile an isolated client."""

import argparse
import json
import os
import shutil
import tempfile
from pathlib import Path

from check_installed_toolchain import (
    EXTENSION_SOURCE_MANIFEST, isolated_home, properties, publish_extension, run,
)

ROOT = Path(__file__).resolve().parents[1]
EXAMPLES = ROOT / "examples/verified-collections"
TESTS = ROOT / "tests/installed-toolchain/collections"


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


def check_collection(name, compiler, launcher, directory):
    home = directory / "toolchain"
    env = {**os.environ, "JAVA_OPTS": f'{os.environ.get("JAVA_OPTS", "")} "-Dlymc.home={home}"'}
    version = properties((EXAMPLES / name / EXTENSION_SOURCE_MANIFEST).read_bytes())["version"]
    releases = home / "extensions/LymStdlib"
    releases.mkdir(parents=True)
    check_representation(name, compiler, launcher, next((EXAMPLES / name).glob("stdlib/**/*.lym")), directory, env)
    with tempfile.TemporaryDirectory(dir=directory) as work:
        publisher = Path(work)
        source = shutil.copytree(EXAMPLES / name, publisher / "source")
        provider, = source.glob("stdlib/**/*.lym")
        descriptor, _, published = publish_extension(
            compiler, publisher, source, releases / version, provider, version, isolated_home(env, publisher / "state"),
        )
    print(f"{name} published in {published:.2f}s (interface {descriptor['interface.sha256']})", flush=True)

    client = shutil.copytree(EXAMPLES / f"{name}-client", directory / "consumer")
    consumer = isolated_home(env, directory / "client-home")
    program = client / "main.jar"
    _, compiled = run(compiler, ["main", "--project", str(client), "--jar", str(program)], client, consumer)
    output, executed = run(launcher, [str(program)], client, consumer)
    expected = json.loads((TESTS / name / "Expected.json").read_text(encoding="utf-8"))
    results = [line.removeprefix("result: ") for line in output if line.startswith("result: ")]
    if len(results) != 1 or json.loads(results[0]) != expected:
        raise RuntimeError(f"{name} expected {expected}, got {output}")
    print(f"{name} client compiled in {compiled:.2f}s and ran {len(expected)} cases in {executed:.2f}s", flush=True)

    # Reuse the same project and cache for violations of visibility and public contracts.
    invalid = TESTS / name
    for source in [invalid / "Rejected.lym", *sorted(invalid.glob("Rejected?*.lym"))]:
        shutil.copyfile(source, client / "src/app/Main.lym")
        reason_file = source.with_name("Reason" + source.stem.removeprefix("Rejected") + ".txt")
        reason = reason_file.read_text(encoding="utf-8").strip()
        _, rejected = run(compiler, ["check", "--project", str(client)], client, consumer, rejection=[reason])
        print(f"{name} {source.name} rejected in {rejected:.2f}s ({reason})", flush=True)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--compiler", type=Path, default=ROOT / "src/toolchain/build/install/lymc/bin/lymc")
    parser.add_argument("--launcher", type=Path, default=ROOT / "src/runtime-jvm/build/install/lym/bin/lym")
    collections = ("array-list", "tree-map")
    parser.add_argument("names", nargs="*", default=collections)
    args = parser.parse_args()
    for name in args.names:
        if name not in collections:
            parser.error(f"unknown collection {name}")
        with tempfile.TemporaryDirectory(prefix=f"lym-{name}-") as work:
            check_collection(name, args.compiler, args.launcher, Path(work))


if __name__ == "__main__":
    main()
