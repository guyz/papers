"""Paired trials on public inputs. Run a separate CPU/Metal and softmax audit after timing."""
import gzip, hashlib, json, os, subprocess, sys, tempfile
from pathlib import Path
from statistics import median

here=Path(__file__).resolve().parent
build,save=(Path(p).resolve() for p in sys.argv[1:3])
save.mkdir(exist_ok=True,parents=True)
extra=Path(sys.argv[3]).resolve() if len(sys.argv)>3 else None
env=dict(os.environ,VECLIB_MAXIMUM_THREADS="1",GPU_CUT="10",GPU_THREADS="128",GPU_GROUPS="1024")
for v in ("GPU_TEST","CPU_ONLY","CPU_ANSWER"):
    env.pop(v,None)
inputs=[]
if not extra:
    for name,row in json.loads((here/"heads.json").read_text()).items():
        inputs.append((name,row,here/"fixtures",11))
    for name,row in json.loads((here/"long/inputs.json").read_text())["prefixes"].items():
        inputs.append((name,row,here/"long",int(name).bit_length()-1))
else:
    for name,row in json.loads((extra/"heads.json").read_text()).items():
        inputs.append((name,row,extra,14))
    (save/"segments.json").write_bytes((extra/"heads.json").read_bytes())

def execute(exe,raw,row,trials,test=False):
    options=dict(env)
    if test:
        options["GPU_TEST"]="1"
    log=subprocess.check_output([build/exe,raw,str(row["step"]),str(trials)],env=options,cwd=here,text=True)
    log=log.replace(str(raw),raw.name)
    expected=13 if exe.startswith("rounded") else 10
    assert f"corruptions_rejected={expected}" in log
    assert "cut=10 threads=128 groups=1024" in log
    if test:
        assert "identical_bytes=1" in log
    rows=[]
    for t in log.splitlines():
        if t.startswith("input="):
            packet=dict(x.split("=") for x in t.split())
            assert int(packet["total"])==sum(int(packet[k]) for k in ("claim","prefix","hist","proof"))
            assert packet["challenge"]=="16"
        if t.startswith("trial="):
            vals=dict(z.split("=") for z in t.split())
            rows.append(dict(size=int(packet["total"]),**{k:float(vals[k]) for k in ("prove","verify","answer","prep","gkr")}))
    assert len(rows)==trials
    return rows,log

def read_input(target,name,row,folder):
    blob=gzip.decompress((folder/(name+".bin.gz")).read_bytes())
    assert hashlib.sha256(blob).hexdigest()==row["sha256"]
    target.write_bytes(blob)

with tempfile.TemporaryDirectory() as tmp:
    data={}
    for i,(name,row,folder,logn) in enumerate(inputs):
        f=Path(tmp)/(name+".bin")
        read_input(f,name,row,folder)
        data[name]={}
        for method in (["packed","rounded"] if i%2==0 else ["rounded","packed"]):
            trials,log=execute(method+str(logn),f,row,5)
            (save/(name+"-"+method+".txt")).write_text(log)
            data[name][method]=trials
            print(name,method,trials[0]["size"],median(v["prove"] for v in trials),flush=True)
    summary={}
    for method in ("packed","rounded"):
        records=[z for d in data.values() for z in d[method]]
        a={k:median(v[k] for v in records) for k in records[0]}
        for speed in (1000,10000):
            a[f"estimate_{speed}"]=median(x["prove"]+x["verify"]+.008*(x["size"]+16)/speed for x in records)
        summary[method]=a
    summary["savings_pct"]=[100*(1-d["rounded"][0]["size"]/d["packed"][0]["size"]) for d in data.values()]
    (save/"summary.json").write_text(json.dumps(summary,indent=2)+"\n")
    print(summary,flush=True)
    with (save/"audit.txt").open("w") as audit:
        for name,row,folder,logn in inputs:
            f=Path(tmp)/(name+".bin")
            read_input(f,name,row,folder)
            _,log=execute("rounded"+str(logn),f,row,0,True)
            (save/(name+"-check.txt")).write_text(log)
            line=subprocess.check_output([build/("rounded_audit"+str(logn)),f,str(row["step"])],cwd=here,env=env,text=True)
            print(name,line.strip(),file=audit,flush=True)
