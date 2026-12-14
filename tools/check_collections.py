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


def check_collection(name, compiler, launcher, directory):
    home = directory / "toolchain"
    env = {**os.environ, "JAVA_OPTS": f'{os.environ.get("JAVA_OPTS", "")} "-Dlymc.home={home}"'}
    version = properties((EXAMPLES / name / EXTENSION_SOURCE_MANIFEST).read_bytes())["version"]
    releases = home / "extensions/LymStdlib"
    releases.mkdir(parents=True)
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

    # Reuse the same project and cache with a client that violates encapsulation.
    shutil.copyfile(TESTS / name / "Rejected.lym", client / "src/app/Main.lym")
    reason = (TESTS / name / "Reason.txt").read_text(encoding="utf-8").strip()
    _, rejected = run(compiler, ["check", "--project", str(client)], client, consumer, rejection=[reason])
    print(f"{name} invalid client rejected in {rejected:.2f}s ({reason})", flush=True)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--compiler", type=Path, default=ROOT / "src/toolchain/build/install/lymc/bin/lymc")
    parser.add_argument("--launcher", type=Path, default=ROOT / "src/runtime-jvm/build/install/lym/bin/lym")
    parser.add_argument("names", nargs="*", default=["array-list"])
    args = parser.parse_args()
    for name in args.names:
        if name not in ("array-list",):
            parser.error(f"unknown collection {name}")
        with tempfile.TemporaryDirectory(prefix=f"lym-{name}-") as work:
            check_collection(name, args.compiler, args.launcher, Path(work))


if __name__ == "__main__":
    main()
