"""Measure the installed Prelude checker in a fresh JVM (macOS/Linux)."""

import argparse
import hashlib
import json
import os
import platform
from pathlib import Path
import shlex
import shutil
import subprocess
import sys
import tempfile
import time

from check_installed_toolchain import PRELUDE_MANIFEST, check_distribution, check_prelude_report, maintenance_tool


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--java", type=Path, required=True)
    parser.add_argument("--checker", type=Path, required=True)
    parser.add_argument("--toolchain-manifest", type=Path, required=True)
    parser.add_argument("--reports", type=Path, required=True)
    parser.add_argument("--heap", default="512m")
    args = parser.parse_args()
    args.reports.mkdir(parents=True, exist_ok=True)
    report = Path(tempfile.mkdtemp(prefix="run-", dir=args.reports)).resolve()
    print(f"Cold Prelude report: {report}", flush=True)

    installed_checker = args.checker.resolve(strict=True)
    original = installed_checker.parent.parent
    snapshot = report / "installation"
    shutil.copytree(original, snapshot)
    checker = snapshot / installed_checker.relative_to(original)
    packaged = check_distribution(checker, "checker", args.toolchain_manifest.read_bytes())[PRELUDE_MANIFEST]
    compiler_digest = hashlib.sha256()
    for path in sorted(snapshot.rglob("*")):
        if path.is_file():
            compiler_digest.update(path.relative_to(snapshot).as_posix().encode() + b"\0"
                                   + hashlib.sha256(path.read_bytes()).digest())

    java = args.java.resolve(strict=True)
    java_version = subprocess.check_output([java, "-version"], stderr=subprocess.STDOUT, text=True).strip()
    home = report / "home"
    home.mkdir()
    environment = os.environ.copy()
    for key in ("JAVA_TOOL_OPTIONS", "JDK_JAVA_OPTIONS", "_JAVA_OPTIONS", "LYM_MAINTENANCE_OPTS"):
        environment.pop(key, None)
    environment["JAVA_HOME"] = str(java.parent.parent)
    environment["JAVA_OPTS"] = shlex.join([
        "-Xmx" + args.heap, f"-Duser.home={home}", "-XX:FlightRecorderOptions=stackdepth=128",
        f"-XX:StartFlightRecording=filename={report}/sample.jfr,settings=profile",
        "-Xlog:jfr+startup=info:stderr", f"-Xlog:gc:file={report}/gc.log",
    ])
    evidence_path = report / "prelude.json"
    log_path = report / "output.log"
    command = [maintenance_tool(checker), "prelude", "--cold", "--json"]
    start = time.monotonic()
    with evidence_path.open("w") as evidence, log_path.open("w") as log, subprocess.Popen(
        command, cwd=report, env=environment, stdout=evidence, stderr=log,
    ) as child:
        _, status, usage = os.wait4(child.pid, 0)
        child.returncode = os.waitstatus_to_exitcode(status)
    elapsed = time.monotonic() - start

    summary = {
        "java": java_version, "platform": platform.platform(), "compiler_sha256": compiler_digest.hexdigest(),
        "prelude_manifest_sha256": packaged[0], "heap": args.heap, "wall_s": elapsed,
        "user_s": usage.ru_utime, "sys_s": usage.ru_stime,
        "peak_rss_bytes": usage.ru_maxrss * (1 if sys.platform == "darwin" else 1024),
        "exit_code": child.returncode,
    }
    if child.returncode == 0:
        try:
            sources, declarations = check_prelude_report(json.loads(evidence_path.read_text()), packaged)
            summary.update(sources=sources, declarations=declarations)
        except (KeyError, RuntimeError, TypeError, ValueError) as error:
            summary["evidence_error"] = str(error)
    (report / "process.json").write_text(json.dumps(summary, indent=2) + "\n")
    print(json.dumps(summary))
    if child.returncode:
        print(log_path.read_text().rstrip(), file=sys.stderr)
        return child.returncode
    if "evidence_error" in summary:
        print(summary["evidence_error"], file=sys.stderr)
        return 1
    return 0


if __name__ == "__main__":
    sys.exit(main())
