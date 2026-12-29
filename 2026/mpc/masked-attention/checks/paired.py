"""Interleave packed and square GPU trials after choosing the launch settings."""
import gzip
import hashlib
import json
import os
from pathlib import Path
import statistics
import subprocess
import sys
import tempfile

here = Path(__file__).resolve().parent
bindir = Path(sys.argv[1]).resolve()
logs = Path(sys.argv[2]).resolve()
logs.mkdir(exist_ok=True, parents=True)
env = dict(os.environ, VECLIB_MAXIMUM_THREADS="1", GPU_CUT="10",
           GPU_GROUPS="4096", GPU_THREADS="128")
for key in ("CPU_ONLY", "CPU_ANSWER", "GPU_TEST"):
    env.pop(key, None)
prefixes = json.loads((here / "long" / "inputs.json").read_text())["prefixes"]
modes = ["packed", "square"]
fields = "answer prep histogram tree gkr prove verify".split()
with tempfile.TemporaryDirectory() as tmp:
    for log in (14, 11):
        n = str(1 << log)
        data = prefixes[n]
        raw = gzip.decompress((here / "long" / (n + ".bin.gz")).read_bytes())
        assert hashlib.sha256(raw).hexdigest() == data["sha256"]
        f = Path(tmp) / (n + ".bin")
        f.write_bytes(raw)
        results = {m: [] for m in modes}
        for batch in range(6):
            for mode in (modes if batch % 2 == 0 else modes[::-1]):
                exe = bindir / (mode + str(log))
                trials = subprocess.check_output([str(exe), str(f), str(data["step"]), "5"],
                                                 env=env, cwd=here, text=True).replace(str(f), f.name)
                assert "corruptions_rejected=10" in trials
                assert "cut=10 threads=128 groups=4096" in trials
                (logs / f"{mode}-{n}-{batch}.txt").write_text(trials)
                rows = [dict(z.split("=") for z in line.split())
                        for line in trials.splitlines() if line.startswith("trial=")]
                assert len(rows) == 5
                results[mode].extend(rows)
                print(n, mode, batch, "prove_ms", statistics.median(float(r["prove"]) for r in rows), flush=True)
        for mode, rows in results.items():
            assert len(rows) == 30
            print(mode, n, "medians", *(f"{k}={statistics.median(float(x[k]) for x in rows):.5f}"
                                        for k in fields), flush=True)
