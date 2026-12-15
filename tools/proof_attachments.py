"""Publish isolated fixtures, then check exact proof identities and dependency reports."""

import hashlib
import os
import re
import shutil
import tempfile
from contextlib import contextmanager
from pathlib import Path

from check_installed_toolchain import maintenance_tool, receipt, run
from proof_resources import check_client


def isolated_environment(directory):
    home = directory / "state"
    home.mkdir()
    options = os.environ.get("JAVA_OPTS", "-Xmx512m")
    return {**os.environ, "JAVA_OPTS": f'{options} "-Duser.home={home}" "-Dlymc.home={directory / "installation"}"'}


def digest_of(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


class Issuer:
    def __init__(self, audit, directory):
        self.audit = audit
        self.directory = directory
        self.environment = isolated_environment(directory)
        self.libraries = []
        self.client_inputs = None

    def sources(self, root, side, names, libraries=()):
        source_root = self.directory / side
        files = []
        for name in names:
            path = source_root / name
            path.parent.mkdir(parents=True, exist_ok=True)
            files.append(str(shutil.copy2(root / name, path)))
        return ["--source-root", str(source_root), *libraries, *files]

    def publish(self, owner, root, paths, stage="publish", *, side="provider", dependencies=(), archive=None):
        inputs = ["--module", owner, *self.sources(root, side, paths, dependencies)]
        return inputs, self.publish_inputs(archive or owner, inputs, stage)

    def publish_inputs(self, archive, inputs, stage="publish"):
        library = self.directory / f"{archive}.lymlib"
        lines = self.audit.run(stage, self.audit.checker, [
            "publish", "--output", str(library), *inputs,
        ], self.directory, self.environment)
        digest, identity = receipt(lines, "sha256"), receipt(lines, "publication")
        if digest != digest_of(library):
            raise RuntimeError(f"incorrect published file digest for {archive}")
        self.libraries.extend(["--library", str(library), digest])
        fields = {"publication": identity, "sha256": digest}
        self.audit.record(stage, **(fields if stage == "publish" else {stage: fields}))
        return identity

    def profile_client(self, inputs, prefix=""):
        # A profile must neither consume nor prime the issuer's cache or another variant.
        if self.audit.profile:
            with tempfile.TemporaryDirectory(prefix="lym-session-") as directory:
                check_client(self.audit, inputs, self.directory, isolated_environment(Path(directory)), prefix)

    def export(self, name, inputs, publication=None, *, support=False, label=None):
        # A negative control can supply another publication's proof of the very same name.
        key = label or name
        if key in self.audit.files or support and not publication or label and not publication:
            raise ValueError(f"duplicate or unpinned support export for {name}")
        if self.audit.profile and not publication:
            if self.client_inputs is None:
                self.profile_client(inputs)
                self.client_inputs = list(inputs)
            elif inputs != self.client_inputs:
                raise ValueError(f"unmeasured customer inputs for {name}")
        # Encoded file identities and overloads need not fit in one filesystem component.
        path = self.audit.receiver / f"{len(self.audit.files)}.lymproof"
        pin = ["--publication", publication] if publication else []
        if support:
            pin.append("--support")
        lines = self.audit.run(key, self.audit.maintenance, [
            "export-proof", name if support else name.split(".")[-1], "--output", str(path), *pin, *inputs,
        ], self.directory, self.environment)
        digest, owner = receipt(lines, "sha256"), receipt(lines, "publication")
        if f"exported proof {name}" not in lines or publication and owner != publication:
            raise RuntimeError(f"incorrect export identity for {name}: {lines}")
        if digest != digest_of(path):
            raise RuntimeError(f"incorrect proof digest for {name}")
        self.audit.files[key] = {"publication": owner, "sha256": digest, "bytes": path.stat().st_size}
        if label:
            self.audit.files[key]["target"] = name
        self.audit.proofs[key] = [str(path), digest]
        self.audit.record(key, attachments=self.audit.files.copy())

    def reject_wrong_publication(self, name, inputs):
        path, digest = self.audit.proofs[name]
        publication = self.audit.files[name]["publication"]
        wrong = ("1" if publication[0] == "0" else "0") + publication[1:]
        self.audit.run("wrongPublication", self.audit.maintenance, [
            "export-proof", name, "--output", path, "--publication", wrong, *inputs,
        ], self.directory, self.environment, rejection=[f"publication mismatch for '{name}'", publication, wrong])
        if digest_of(Path(path)) != digest:
            raise RuntimeError("rejected export replaced the existing proof")
        self.audit.record("wrongPublication", rejectedMismatchedPublication=True)

    def export_worker(self, name, inputs, publication):
        path = self.audit.receiver / f"{len(self.audit.workers)}.lymworker"
        lines = self.audit.run(name, self.audit.maintenance, [
            "export-worker", name, "--output", str(path), "--publication", publication, *inputs,
        ], self.directory, self.environment)
        digest, owner = receipt(lines, "sha256"), receipt(lines, "publication")
        symbol, = [line.removeprefix("exported worker ") for line in lines if line.startswith("exported worker ")]
        if (not re.fullmatch(re.escape(name) + r"\$overload[0-9a-f]{64}", symbol) or owner != publication
                or symbol in self.audit.workers or digest != digest_of(path)):
            raise RuntimeError(f"incorrect worker receipt for {name}: {lines}")
        self.audit.workers[symbol] = [str(path), digest]
        self.audit.worker_files[symbol] = {"publication": owner, "sha256": digest, "bytes": path.stat().st_size}
        self.audit.record(name, workers=self.audit.worker_files.copy())
        return symbol

    def dependencies(self, name):
        """Learn the exact support names requested by the customer before the issuer goes away."""
        output = self.audit.run("requests", self.audit.maintenance, [
            "verify-proof", name, *self.audit.proofs[name],
        ], self.directory, self.environment)
        return {line.split()[1]: receipt(line.split(), "publication") for line in output if line.startswith("opaque ")}


def names(values):
    return f"[{', '.join(sorted(values))}]"


def check_prelude_work(process):
    """Each installed issuer checks the Prelude once. The receiver checks its own copy."""
    action = process["action"]
    if process["exitCode"] or action not in {"export-proof", "export-worker", "verify-proof"}:
        return
    visits = [p["phase"] for p in process["phases"] if p["phase"].endswith(("/prelude-install", "/prelude-reuse"))]
    expected = ["source-check/prelude-install"]
    if action.startswith("export-"):
        kind = action.removeprefix("export-")
        expected.append(f"publication/{kind}-preflight/source-check/prelude-reuse")
    if visits != expected:
        raise RuntimeError(f"unexpected Prelude checks in {action}: {visits}")


class ProofAudit:
    def __init__(self, checker, record, receiver, *, profile=False):
        self.checker, self.maintenance = checker, maintenance_tool(checker)
        self.report, self.receiver = record, receiver
        self.files, self.proofs, self.elapsed = {}, {}, {}
        self.worker_files, self.workers = {}, {}
        self.profile, self.processes = profile, {}
        self.rules = None
        self.environment = isolated_environment(receiver)

    def record(self, stage, **fields):
        if self.profile:
            fields["processes"] = self.processes.copy()
        self.report(stage, seconds=self.elapsed.copy(), **fields)

    def run(self, stage, tool, arguments, directory, environment, rejection=None):
        metrics = {} if self.profile else None
        lines, self.elapsed[stage] = run(tool, arguments, directory, environment, rejection, metrics=metrics)
        if self.profile:
            check_prelude_work(metrics)
            self.processes[stage] = metrics
        return lines

    @contextmanager
    def issue(self):
        with tempfile.TemporaryDirectory(prefix="lym-issuer-") as staging:
            yield Issuer(self, Path(staging))

    def command(self, name, additions, complete, workers=()):
        args = ["verify-proof", self.files[name].get("target", name), *self.proofs[name]]
        for dependency in additions:
            args.extend(["--with-proof", *self.proofs[dependency]])
        for worker in workers:
            args.extend(["--with-worker", *self.workers[worker]])
        if complete:
            args.append("--complete")
        return args

    def reject(self, stage, name, additions, diagnostic, *, workers=()):
        self.run(stage, self.maintenance, self.command(name, additions, True, workers), self.receiver,
                 self.environment, rejection=[diagnostic])
        self.record(stage, **{stage: diagnostic})

    def verify(self, stage, name, additions=(), *, pending=None, verified=(), package=(), actual=(), claims=None,
               paths=None, required_workers=(), workers=(), definitions=(), declarations=None):
        # The issuer's source, libraries and cache must already have been deleted. Each run gets a new JVM.
        pending, claims = pending or {}, claims or {}
        if not set(workers).issubset(required_workers):
            raise ValueError(f"unexpected worker submission for {name}")
        missing = set(required_workers).difference(workers)
        command = self.command(name, additions, not (pending or missing or definitions), workers)
        if declarations is not None:
            command.append("--declarations")
        lines = self.run(stage, self.maintenance, command, self.receiver, self.environment)
        rules = [line for line in lines if line.startswith("kernelRules=[")]
        if len(rules) != 1 or rules == ["kernelRules=[]"] or self.rules is not None and rules != self.rules:
            raise RuntimeError(f"inconsistent kernel rules for {name}")
        self.rules = rules
        reported = {axiom for values in claims.values() for axiom in values}
        target = self.files[name].get("target", name)
        expected = [
            f"verified proof {target} publication={self.files[name]['publication']}",
            *(f"declarations publication={pin} module={module} retained={count} reached={names(used)}"
              for (pin, module), (count, used) in sorted((declarations or {}).items())),
            f"verified={names({target, *verified})}", f"opaque={names(pending)}",
            *(f"opaque {entry} publication={pending[entry]}" for entry in sorted(pending)),
            f"opaqueDefinitions={names(definitions)}",
            *(f"pendingWorker {entry} publication={self.worker_files[entry]['publication']}" for entry in sorted(missing)),
            *(f"verifiedWorker {entry} publication={self.worker_files[entry]['publication']}" for entry in sorted(workers)),
            f"packageAxioms={names(package)}", f"axioms={names(actual)}",
            f"reportedAxioms={names(reported)}",
            *(f"issuer {entry} axioms={names(claims[entry])}" for entry in sorted(claims)),
        ]
        dependency_lines = [line for line in lines if line.startswith("dependency ")]
        endpoints = [line.split(" -> ")[-1] for line in dependency_lines]
        # A linked computation with only a published type can be both an opaque
        # definition and a pending worker. Its dependency path is unique.
        required_endpoints = {*pending, *actual, *definitions, *(f"{w}.$linkedEntry" for w in required_workers)}
        if (lines != [*expected, *dependency_lines, *rules]
                or sorted(endpoints) != sorted(required_endpoints)
                or any(not line.startswith(f"dependency {target} -> ") for line in dependency_lines)
                or paths is not None and dependency_lines != paths):
            raise RuntimeError(f"unexpected {stage} proof audit: {[line for line in lines if line not in rules]}")
        self.record(stage, **{stage: lines})
        return dependency_lines
