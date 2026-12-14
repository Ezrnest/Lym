"""Per-process measurements for the optional macOS/Linux proof audit profile."""

import hashlib
import json
import os
import platform
import re
import subprocess
import sys
import tempfile
import time
from pathlib import Path


def toolchain(checker):
    if sys.platform not in {"darwin", "linux"} or not hasattr(os, "wait4"):
        raise RuntimeError("proof resource measurements require macOS or Linux with wait4")
    installation = checker.parent.parent
    digest = hashlib.sha256()
    for path in sorted(installation.rglob("*")):
        if path.is_file():
            digest.update(path.relative_to(installation).as_posix().encode() + b"\0"
                          + hashlib.sha256(path.read_bytes()).digest())
    java = str(Path(os.environ["JAVA_HOME"]) / "bin/java") if os.getenv("JAVA_HOME") else "java"
    version = subprocess.run([java, "-version"], check=True, capture_output=True, text=True, timeout=10)
    return {"platform": platform.platform(), "checkerSha256": digest.hexdigest(),
            "java": next(line for line in version.stderr.splitlines() if 'version "' in line)}


def phases(log):
    """Preserve nesting. Two source checks in the same JVM have separate paths."""
    active, completed, other = [], [], []
    for line in log.splitlines():
        if not line.startswith("timing "):
            other.append(line)
            continue
        _, phase, state, *values = line.split()
        if state == "started":
            active.append(phase)
            continue
        if not active or active[-1] != phase or state not in {"finished", "failed"}:
            raise RuntimeError(f"unmatched timing line: {line}")
        if not values or not re.fullmatch(r"\d+ms", values[0]):
            raise RuntimeError(f"missing phase duration: {line}")
        counters = dict(field.split("=", 1) for field in values[1:])
        completed.append({"phase": "/".join(active), "status": state, "wallMs": int(values[0][:-2]),
                          **{k: int(v) for k, v in counters.items()}})
        active.pop()
    if active or not completed:
        raise RuntimeError(f"incomplete timing output: {log}")
    return completed, "\n".join(other)


def measure(command, cwd, environment, timeout, report):
    # wait4(pid) gives this JVM's peak even when another fixture runs concurrently.
    # Files avoid a pipe deadlock while preserving the launcher's separate output streams.
    with tempfile.TemporaryFile() as out, tempfile.TemporaryFile() as err:
        started = time.monotonic()
        with subprocess.Popen([*command, "--timings"], cwd=cwd, env=environment, stdout=out, stderr=err) as process:
            while True:
                pid, status, usage = os.wait4(process.pid, os.WNOHANG)
                if pid:
                    process.returncode = os.waitstatus_to_exitcode(status)
                    break
                if time.monotonic() - started >= timeout:
                    process.kill()
                    raise subprocess.TimeoutExpired(command, timeout)
                time.sleep(0.005)
        seconds = time.monotonic() - started
        out.seek(0)
        err.seek(0)
        output = out.read().decode()
        raw_log = err.read().decode()
    report.update(action=command[1], exitCode=process.returncode, wallSeconds=seconds,
                  userSeconds=usage.ru_utime, systemSeconds=usage.ru_stime,
                  peakRssBytes=usage.ru_maxrss * (1 if sys.platform == "darwin" else 1024))
    report["phases"], log = phases(raw_log)
    if process.returncode == 0 and any(phase["status"] != "finished" for phase in report["phases"]):
        raise RuntimeError(f"failed phase in successful command: {report}")
    return subprocess.CompletedProcess(command, process.returncode, output, log)


def check_client(audit, inputs, directory, environment, prefix=""):
    """Check cold, repeat unchanged in memory, then restore in a different process."""
    first = audit.run(prefix + "session", audit.maintenance, ["check-session", *inputs], directory, environment)
    reports = json.loads("\n".join(first))
    restored = audit.run(prefix + "restore", audit.checker, ["check", "--work", "--json", *inputs], directory, environment)
    reports["restore"] = json.loads("\n".join(restored))
    identity = ("packages", "kernelRules", "trustSummary", "trustedInterfacePublications")
    source_modules = {package["module"] for package in reports["first"]["packages"]}
    if not source_modules:
        raise RuntimeError("session check has no customer modules")
    for mode, flag in (("first", "rebuilt"), ("repeat", "reused"), ("restore", "restored")):
        report = reports[mode]
        if not report["passed"] or any(report[k] != reports["first"][k] for k in identity):
            raise RuntimeError(f"customer checks disagree at {mode}: {report}")
        modules = {module["module"]: module for module in report["moduleChecks"]}
        for name in source_modules:
            work = modules[name]
            if (not work[flag] or work["artifactFallback"] is not None
                    or mode == "first" and not work["published"]
                    or mode != "first" and (work["elaborationAttempts"] or work["generatedContractConditions"])):
                raise RuntimeError(f"unexpected {mode} work in {name}: {work}")
    sources = [Path(arg) for arg in inputs if arg.endswith((".lym", ".lymx"))]
    work = {
        "sources": len(sources), "sourceBytes": sum(path.stat().st_size for path in sources),
        "sourcesSha256": [hashlib.sha256(path.read_bytes()).hexdigest() for path in sources],
        "reports": reports,
    }
    audit.record(prefix + "clientWork", **{prefix + "clientWork": work})
