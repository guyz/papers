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
    "Strong23.Expand.cuts", "Strong23.Expand.partitionSize", "Strong23.Family.explicitSeparation",
    "Strong23.Matching.maximalCount", "Strong23.Ordinary.spanIff",
    "Strong23.Replication.products", "Strong23.policyBound",
    "Strong23.exponentialSeparation", "Strong23.noPolynomialConversion",
    "Strong23.averageAndMaximum", "Strong23.Family.finiteLower", "Strong23.Dimensions.spanSize",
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
        for line in source.read_text().splitlines():
            if line.startswith("namespace "):
                stack.append(line.split()[1])
            elif line.startswith("end "):
                if not stack or stack.pop() != line.split()[1]:
                    sys.exit(f"Namespace mismatch in {source}")
            elif line.startswith(("theorem ", "lemma ")):
                names.add(".".join(stack + [line.split()[1]]))
            elif re.search(r"\b(?:sorry|admit|native_decide|axiom)\b", line):
                sys.exit(f"Review placeholder, external decision or assumption in {source}: {line}")
            elif re.match(r"^(?:@\[.*?\]\s*)?(?:(?:private|public|protected)\s+)*(?:lemma|theorem)\s+", line):
                sys.exit(f"Unrecognized declaration in {source}: {line}")
        if stack:
            sys.exit(f"Open namespace in {source}")
    return names


def replay(source):
    module = "Strong23." + source.stem
    log = run("lake", "env", "leanchecker", "-v", module)
    if f"replaying {module}" not in log.splitlines():
        sys.exit(f"No replay evidence for {module}\n{log}")
    return log.rstrip()


def main():
    sources = sorted((root / "Strong23").glob("*.lean"))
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
        if name in required:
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
    print(run(sys.executable, "check.py"), end="")
    independent = root / "checks" / "independent23check.py"
    if not independent.is_file():
        sys.exit(f"Missing independent tests {independent}")
    print(run(sys.executable, str(independent)), end="")
    review = independent.with_name("ModelReview.lean")
    log = run("lake", "env", "lean", "-DwarningAsError=true", str(review))
    for line in log.splitlines():
        match = re.fullmatch(r"'([^ ]+)' (?:does not depend on any axioms|depends on axioms: \[(.*)\])", line)
        if not match or set((match.group(2) or "").split(", ")) - allowed - {""}:
            sys.exit(f"Unexpected statement check {line!r}")
    if "'ModelReview.closed' depends on axioms:" not in log or "sorryAx" in log:
        sys.exit(f"Independent statement check failed\n{log}")
    print(log.rstrip())


if __name__ == "__main__":
    main()
