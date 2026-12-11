"""Measure complete Lym source paths separately from host compilation and execution."""
import json
import os
from pathlib import Path
import shutil
import signal
import subprocess
import time


CASE_SECONDS = 180


def timed_process(label, command, *, limit=CASE_SECONDS, cwd=None, env=None):
    start = time.monotonic()
    with subprocess.Popen(command, stdout=subprocess.PIPE, stderr=subprocess.PIPE,
                          text=True, start_new_session=True, cwd=cwd, env=env) as process:
        try:
            remaining = None if limit is None else max(0, limit - (time.monotonic() - start))
            stdout, stderr = process.communicate(timeout=remaining)
        except (subprocess.TimeoutExpired, KeyboardInterrupt) as reason:
            try:
                os.killpg(process.pid, signal.SIGKILL)
            except ProcessLookupError:
                pass
            stdout, stderr = process.communicate()
            if isinstance(reason, KeyboardInterrupt):
                raise
            raise SystemExit(f"FAIL {label}: exceeded {limit}s\n{stderr}{stdout}") from None
    seconds = time.monotonic() - start
    if limit is not None and seconds > limit:
        raise SystemExit(f"FAIL {label}: took {seconds:.2f}s (limit {limit}s)")
    print(f"{label}: {seconds:.2f}s", flush=True)
    return subprocess.CompletedProcess(command, process.returncode, stdout, stderr)


def run_timed(label, command, *, limit=CASE_SECONDS, expected_exit=0):
    process = timed_process(label, command, limit=limit)
    if process.returncode != expected_exit:
        raise SystemExit(f"{label}: expected exit {expected_exit}, got {process.returncode}\n{process.stderr}{process.stdout}")
    if "--timings" in command and process.stderr:
        print(process.stderr, end="", flush=True)
    return process.stdout


def check_case(compiler, label, args, expected_exit=0):
    stdout = run_timed(f"cold Lym check {label}", [compiler, "check", *args, "--cold", "--json"],
                       expected_exit=expected_exit)
    report = json.loads(stdout)
    if report['stage'] != 'check' or report['passed'] != (expected_exit == 0):
        raise SystemExit(f"{label}: inconsistent checker result\n{stdout}")
    if any(m['reused'] or m['restored'] for m in report['moduleChecks']):
        raise SystemExit(f"{label}: expected a cold source check\n{report['moduleChecks']}")
    return report


def source_project(project, sources):
    for relative, original in sources.items():
        target = project / "src" / relative
        target.parent.mkdir(parents=True, exist_ok=True)
        shutil.copyfile(original, target)
    (project / "lym.project").write_text("source src\n")
