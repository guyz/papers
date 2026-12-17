#!/usr/bin/env python3
"""Build two pinned PCP companions and the Finite29 source theorem under Lean 4.36.

Supply LEAN_BIN and LEAN_PATH as for the main proof, with the compiled
FiniteSampling.olean on the search path. All generated files stay in WORK.
"""
import argparse
import hashlib
import os
from pathlib import Path
import re
import shutil
import subprocess
from concurrent.futures import FIRST_COMPLETED, ThreadPoolExecutor, wait
from zipfile import ZipFile

REVISION = "15e38c39a5ce707abebb2a83b83517276df372f1"
PCP4_URL = "https://codeload.github.com/vosalo/PCP4/zip/" + REVISION
PCP4_SHA = "b5cf4e14304e3d203f719ace5230cc3fd522465b1d91870563a7843bd9e27145"
PCP5_URL = "https://zenodo.org/records/24778217/files/lean-pcp5-main.zip?download=1"
PCP5_SHA = "499854f5dde11a9ad8290523e3570aa8617b2705d851dfa616f0bc8c465ea038"

# Lean 4.36 renamed the induction alternative in Nat.strong_induction_on.
# Mathlib 4.36's stronger log lemma takes the base explicitly and drops
# the old proof of 1 < b. Check each replacement against its exact context.
PATCHES = {
    name: ("| h n ih =>", "| ind n ih =>")
    for name in ("InterleavedReentries", "Simulation", "Stage12General")
}
PATCHES["CapacityInvariant"] = (
    "Nat.pow_pred_clog_lt_self (b := 2) (by omega) hn",
    "Nat.pow_pred_clog_lt_self 2 hn",
)


def archive(local, work, name, url, expected):
    if local is None:
        local = work / (name + ".zip")
        print("Fetching", url, flush=True)
        subprocess.run(["curl", "-fsSL", "--retry", "3", "--max-time", "180",
                        "--output", local, url], check=True)
    actual = hashlib.sha256(local.read_bytes()).hexdigest()
    if actual != expected:
        raise SystemExit(f"{local} has unexpected SHA-256 {actual}")
    print(f"{name} SHA-256 {actual}", flush=True)
    return local


def prepare(src, pcp4, pcp5, module):
    with ZipFile(pcp4) as z:
        for name in z.namelist():
            m = re.fullmatch(rf"PCP4-{REVISION}/(PCP4\w+\.lean)", name)
            if m:
                (src / m[1]).write_bytes(z.read(name))
    patched = set()
    with ZipFile(pcp5) as z:
        for name in z.namelist():
            m = re.fullmatch(r"lean-pcp5-main/Pcp5Lean/(\w+)\.lean", name)
            if not m:
                continue
            data = z.read(name)
            if m[1] in PATCHES:
                old, new = (s.encode() for s in PATCHES[m[1]])
                if data.count(old) != 1:
                    raise SystemExit(f"Unexpected patch context in {name}")
                data = data.replace(old, new)
                patched.add(m[1])
                print(f"Adapted {m[1]} for Lean 4.36", flush=True)
            (src / "Pcp5Lean" / (m[1] + ".lean")).write_bytes(data)
    if patched != PATCHES.keys():
        raise SystemExit("Missing companion sources")
    bridge = Path(__file__).resolve().with_name("Source.lean").read_text(encoding="utf-8")
    bridge = bridge.replace("import FiniteSampling\n", f"import {module}\n", 1)
    (src / "Source.lean").write_text(bridge, encoding="utf-8")


def plan(src):
    files, deps = {}, {}

    def visit(name):
        if name in files:
            return
        f = src.joinpath(*name.split(".")).with_suffix(".lean")
        files[name] = f
        imports = re.findall(r"^import ((?:Pcp5Lean\.|PCP4)[\w.]+)",
                             f.read_text(encoding="utf-8"), re.MULTILINE)
        deps[name] = set(imports)
        for dep in imports:
            visit(dep)

    visit("Source")
    if (sum(x.startswith("PCP4") for x in files) != 25 or
            sum(x.startswith("Pcp5Lean.") for x in files) != 110):
        raise SystemExit("Unexpected dependency closure")
    return files, deps


def build(work, lean, env, jobs):
    src = work / "src"
    files, deps = plan(src)

    def compile_one(name):
        dest = (work / "lib").joinpath(*name.split(".")).with_suffix(".olean")
        cmd = [lean, "-j2", f"--root={src}", "-o", dest]
        if name.startswith("Pcp5Lean."):
            cmd += ["-Dpp.unicode.fun=true", "-DrelaxedAutoImplicit=false",
                    "-DmaxSynthPendingDepth=3"]
        log = work / "log" / (name + ".log")
        with log.open("wb") as f:
            proc = subprocess.run(cmd + [files[name]], cwd=src, env=env,
                                  stdout=f, stderr=subprocess.STDOUT)
        if proc.returncode or not dest.is_file():
            raise SystemExit(f"Failed to build {name}, see {log}\n{log.read_text()}")

    ready, remaining, running = set(), set(files), {}
    with ThreadPoolExecutor(max_workers=jobs) as pool:
        while remaining or running:
            for name in sorted(remaining):
                if len(running) == jobs:
                    break
                if deps[name] <= ready:
                    running[pool.submit(compile_one, name)] = name
                    remaining.remove(name)
            if not running:
                raise SystemExit("Circular imports")
            done, _ = wait(running, return_when=FIRST_COMPLETED)
            for job in done:
                job.result()
                name = running.pop(job)
                ready.add(name)
                print(f"[{len(ready)}/{len(files)}] {name}", flush=True)
    audit = (work / "log" / "Source.log").read_text(encoding="utf-8")
    print(audit, end="")
    match = re.search(r"'Finite29\.source' depends on axioms:\s*\[([^\]]*)\]", audit)
    if not match or set(match[1].replace(" ", "").split(",")) != {
            "propext", "Classical.choice", "Quot.sound"}:
        raise SystemExit("Unexpected source theorem axiom dependencies")


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("work", type=Path, help="new or empty build directory")
    p.add_argument("--jobs", type=int, default=3, help="concurrent Lean processes")
    p.add_argument("--pcp4", type=Path, help="local PCP4 ZIP, bypass the download")
    p.add_argument("--pcp5", type=Path, help="local Lean PCP5 ZIP, bypass the download")
    p.add_argument("--module", choices=["FiniteSampling", "GraphBase"],
                   default="FiniteSampling", help="compiled module defining the tiles")
    args = p.parse_args()
    work = args.work.resolve()
    if work.exists() and (not work.is_dir() or any(work.iterdir())):
        p.error("WORK must be new or empty")
    if args.jobs < 1:
        p.error("--jobs must be positive")
    lean = shutil.which(os.environ.get("LEAN_BIN", "lean"))
    if not lean:
        p.error("set LEAN_BIN to the Lean 4.36.0 executable")
    lean = Path(lean).absolute()
    version = subprocess.check_output([lean, "--version"], text=True).strip()
    if not version.startswith("Lean (version 4.36.0,"):
        p.error(f"expected Lean 4.36.0, found {version}")
    print(version, flush=True)
    paths = [Path(s).absolute() for s in os.getenv("LEAN_PATH", "").split(os.pathsep) if s]
    for name in ("Mathlib", args.module):
        if not any((path / (name + ".olean")).is_file() for path in paths):
            p.error("LEAN_PATH must include " + name + ".olean")
    for folder in ("src/Pcp5Lean", "lib/Pcp5Lean", "log"):
        (work / folder).mkdir(parents=True)
    pcp4 = archive(args.pcp4, work, "pcp4", PCP4_URL, PCP4_SHA)
    pcp5 = archive(args.pcp5, work, "pcp5", PCP5_URL, PCP5_SHA)
    prepare(work / "src", pcp4, pcp5, args.module)
    search = os.pathsep.join(map(str, [work / "lib", *paths]))
    build(work, lean, dict(os.environ, LEAN_PATH=search), args.jobs)
    print("Compiled", work / "lib/Source.olean")


if __name__ == "__main__":
    main()

