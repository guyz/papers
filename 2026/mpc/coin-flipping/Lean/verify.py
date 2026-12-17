"""Build, audit all named project theorems and replay each module separately."""
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path
import os
import re
import subprocess
import sys

root = Path(__file__).resolve().parent
allowed = {"propext", "Classical.choice", "Quot.sound"}
required = {
    "Coin13.Reduction.explicit", "Coin13.Sampling.Bridge.weighted", "Coin13.Protocol.sampled_paths_bound",
    "Coin13.Protocol.thrMean_eq_attack", "Coin13.Reduction.Pilot.bound", "Coin13.FailStop.attack_outR",
    "Coin13.Reduction.finite", "Coin13.Reduction.polynomial", "Coin13.Reduction.superlogarithmic",
    "Coin13.Sampling.Fallback.Family.legit", "Coin13.Efficient.exponential",
    "Coin13.Reduction.exponential", "Coin13.Reduction.logarithmic",
    "Coin13.Reduction.sampledSecure", "Coin13.Sampling.Table.count", "Coin13.Sampling.Table.covers",
    "Coin13.Sampling.Fallback.sampled_capped_product", "Coin13.Sampling.Cost.of_legit",
    "Coin13.Threshold.exponential", "Coin13.Threshold.explicit", "Coin13.Threshold.logarithmic",
    "Coin13.effRate", "Coin13.Protocol.ThrSecure.paths_bound", "Coin13.Protocol.effExps_queries",
    "Coin13.Grid.implements", "Coin13.Uniform.capped", "Coin13.Uniform.transfer",
    "Coin13.Prefix.implementation", "Coin13.Selection.agreement", "Coin13.Sampling.Bridge.observable",
    "Coin13.Sampling.Cost.accumulated", "Coin13.Sampling.Fallback.sampled_moment",
    "Coin13.Growing.polynomial", "Coin13.Growing.superlogarithmic",
    "Coin13.System.moment", "Coin13.System.capped_product", "Coin13.System.explicitRate",
    "Coin13.Roots.scalar", "Coin13.Roots.factor", "Coin13.Prefactor.exponential",
    "Coin13.failStopRate", "Coin13.Prefactor.protocolExponential", "Coin13.Protocol.Secure.obs_bound",
    "Coin13.Operational.exponential", "Coin13.Operational.logarithmic", "Coin13.Protocol.FailStopSecure.secure",
    "Coin13.LogRange.logarithmic", "Coin13.scalarIneq_two_rpow", "Coin13.Protocol.Secure.paths_bound", "Coin13.layer_cake", "Variation.stoppedProduct", "Variation.rateCertificate",
}
def run(*cmd):
    env = os.environ.copy()
    env.setdefault("LEAN_NUM_THREADS", "3")
    proc = subprocess.run(cmd, cwd=root, text=True, stdout=subprocess.PIPE,
                          stderr=subprocess.STDOUT, env=env)
    if proc.returncode:
        sys.exit(f"{' '.join(cmd)} returned {proc.returncode}\n{proc.stdout}")
    return proc.stdout


def theorem_names(sources):
    names = set()
    for source in sources:
        stack = []
        sections = []
        for line in source.read_text().splitlines():
            line = re.sub(r"^(?:@\[.*?\]\s+)+", "", line)
            if re.search(r"\b(?:sorry|admit|native_decide|axiom|unsafe|implemented_by)\b", line):
                sys.exit(f"Review prohibited declaration or tactic in {source}: {line}")
            if line.startswith("section "):
                sections.append(line.split()[1])
            elif line.startswith("end ") and sections and sections[-1] == line.split()[1]:
                sections.pop()
            elif line.startswith("namespace "):
                stack.append(line.split()[1])
            elif line.startswith("end "):
                if not stack or stack.pop() != line.split()[1]:
                    sys.exit(f"Namespace mismatch in {source}")
            elif line.startswith(("theorem ", "lemma ")):
                names.add(".".join(stack + [line.split()[1]]))
            elif re.match(r"^(?:@\[.*?\]\s*)?(?:(?:private|public|protected)\s+)*(?:lemma|theorem)\s+", line):
                sys.exit(f"Unrecognized declaration in {source}: {line}")
        if stack or sections:
            sys.exit(f"Open namespace in {source}")
    return names


def replay(source):
    module = ".".join(source.relative_to(root).with_suffix("").parts)
    log = run("lake", "env", "leanchecker", "-v", module)
    if f"replaying {module}" not in log.splitlines():
        sys.exit(f"No replay evidence for {module}\n{log}")
    return log.rstrip()


def main():
    sources = [root / "Variation.lean"] + sorted((root / "Coin13").glob("*.lean"))
    expected = theorem_names(sources)
    if not required.issubset(expected):
        sys.exit(f"Missing main theorems {required - expected}")
    print(run("lake", "env", "lean", "--version").strip(), flush=True)
    print(run("lake", "build"), end="", flush=True)
    report = run("lake", "env", "lean", "-DwarningAsError=true", "Audit.lean")
    seen = set()
    for line in report.splitlines():
        match = re.fullmatch(r"'([^ ]+)' (?:does not depend on any axioms|depends on axioms: \[(.*)\])", line)
        if not match:
            sys.exit(f"Unexpected audit line {line!r}")
        name, deps = match.groups()
        if name in seen:
            sys.exit(f"Duplicate theorem {name}")
        seen.add(name)
        extra = set(deps.split(", ") if deps else []) - allowed
        if extra:
            sys.exit(f"Unexpected assumptions in {name} {extra}")
        print(line, flush=True)
    if expected != seen:
        sys.exit(f"Theorem list differs from audit {expected ^ seen}")
    print(f"{len(seen)} theorem dependency checks passed.", flush=True)
    # Separate processes avoid a crash in multi-module replay on the development Mac.
    jobs = int(os.environ.get("REPLAY_JOBS", "1"))
    with ThreadPoolExecutor(max_workers=jobs) as pool:
        for line in pool.map(replay, sources):
            print(line, flush=True)
    print(f"Replayed all {len(sources)} project modules with declarations.", flush=True)


if __name__ == "__main__":
    main()
