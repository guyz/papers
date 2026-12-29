"""Run separate processes so only one proof tree is resident at a time."""
import gzip, hashlib, json, os, random, statistics, subprocess, sys, tempfile
from pathlib import Path
here = Path(__file__).resolve().parent
bindir = Path(sys.argv[1]).resolve()
logdir = Path(sys.argv[2]).resolve()
logdir.mkdir(parents=True,exist_ok=True)
modes = ['cpu','packed','square']
rng = random.Random(12292026)
def run(path,step,log,mode,count,compare):
    # The CPU switch selects the same code base and canonical transcript.
    exe = bindir / (('square' if mode=='square' else 'packed')+str(log))
    opts = dict(os.environ)
    for k in ('CPU_ONLY','CPU_ANSWER','GPU_TEST','GPU_CUT','GPU_GROUPS','GPU_THREADS'):
        opts.pop(k,None)
    opts.update(VECLIB_MAXIMUM_THREADS='1',GPU_CUT='12')
    if mode=='cpu':opts.update(CPU_ONLY='1')
    if compare and mode!='cpu':opts.update(GPU_TEST='1')
    result = subprocess.check_output([str(exe),str(path),str(step),str(count)],
        cwd=here,env=opts,text=True).replace(str(path),path.name)
    if 'GPU_TEST' in opts:assert 'identical_bytes=1' in result
    assert 'corruptions_rejected=10' in result
    (logdir/(path.stem+'-'+mode+'.txt')).write_text(result)
    rows=[]
    for line in result.splitlines():
        if line.startswith("input="):
            statement = dict(x.split('=') for x in line.split())
        if line.startswith("trial="):
            row=dict((k,float(v))for k,v in (x.split('=')for x in line.split()))
            row.update(total_bytes=int(statement['total']),proof_bytes=int(statement['proof']),
                       overhead=row['prove']-row['answer'])
            rows.append(row)
    assert len(rows)==count
    return rows

def median(rows):
    return {k:round(statistics.median(x[k] for x in rows),5) for k in rows[0] if k!='trial'}

def process(d,name,data,step,log,count,compare):
    f=d/(name+'.bin')
    f.write_bytes(data)
    order=list(modes)
    rng.shuffle(order)
    out={}
    for mode in order:
        out[mode]=run(f,step,log,mode,count,compare)
        m=median(out[mode])
        print(name,mode,m['prove'],m['verify'],flush=True)
    return out

report={}
with tempfile.TemporaryDirectory() as tmp:
    d=Path(tmp)
    if '--heads' in sys.argv or len(sys.argv)==3:
        all_heads={k:[]for k in modes}
        for tag,t in json.loads((here/'heads.json').read_text()).items():
            raw=gzip.decompress((here/'fixtures'/(tag+'.bin.gz')).read_bytes())
            assert hashlib.sha256(raw).hexdigest()==t['sha256']
            results=process(d,tag,raw,t['step'],11,7,True)
            for k in modes:all_heads[k].extend(results[k])
        assert all(len(v)==42 for v in all_heads.values())
        report['six']={k:median(v)for k,v in all_heads.items()}
        (logdir/'heads.json').write_text(json.dumps(report['six'],indent=2)+'\n')
    if '--scale' in sys.argv or len(sys.argv)==3:
        info=json.loads((here/'long/inputs.json').read_text())
        table={}
        for n,t in info['prefixes'].items():
            raw=gzip.decompress((here/'long'/(n+'.bin.gz')).read_bytes())
            assert len(raw)==int(n)*256*3 and hashlib.sha256(raw).hexdigest()==t['sha256']
            log=int(n).bit_length()-1
            results=process(d,n,raw,t['step'],log,5 if log==14 else 7,log<=12)
            table[n]={k:median(v) for k,v in results.items()}
            (logdir/'scaling.json').write_text(json.dumps(table,indent=2)+'\n')
        report.update(table)
