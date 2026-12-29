"""Compare row codecs on the same packed head and kernel configuration."""
import gzip
import hashlib
import json
import os
from pathlib import Path
from statistics import median
import subprocess
import sys
import tempfile

here = Path(__file__).resolve().parent
names = ["serial", "parallel"]
bins = dict(zip(names, [Path(p).resolve() for p in sys.argv[1:3]]))
logs = Path(sys.argv[3]).resolve()
logs.mkdir(exist_ok=True, parents=True)
env = dict(os.environ, VECLIB_MAXIMUM_THREADS="1", GPU_CUT="10",
           GPU_GROUPS="1024", GPU_THREADS="128")
for key in ("CPU_ONLY", "CPU_ANSWER", "GPU_TEST"):
    env.pop(key, None)
data = json.loads((here / "long" / "inputs.json").read_text())["prefixes"]["16384"]
raw = gzip.decompress((here / "long" / "16384.bin.gz").read_bytes())
assert hashlib.sha256(raw).hexdigest() == data["sha256"]
with tempfile.TemporaryDirectory() as tmp:
    f = Path(tmp) / "16384.bin"
    f.write_bytes(raw)
    results = {m: [] for m in names}
    for batch in range(6):
        for mode in (names if batch % 2 == 0 else names[::-1]):
            trials = subprocess.check_output([str(bins[mode] / "packed14"), str(f), str(data["step"]), "5"],
                                             env=env, cwd=here, text=True).replace(str(f), f.name)
            assert "corruptions_rejected=10" in trials
            assert "cut=10 threads=128 groups=1024" in trials
            (logs / f"{mode}-{batch}.txt").write_text(trials)
            rows = [dict(z.split("=") for z in line.split())
                    for line in trials.splitlines() if line.startswith("trial=")]
            assert len(rows) == 5
            results[mode].extend(rows)
            print(mode, batch, "prove_ms", median(float(r["prove"]) for r in rows), flush=True)
    fields = "answer prep histogram tree gkr prove read verify".split()
    for mode, rows in results.items():
        assert len(rows) == 30
        print(mode, "medians", *(f"{k}={median(float(x[k]) for x in rows):.5f}"
                                 for k in fields), flush=True)
