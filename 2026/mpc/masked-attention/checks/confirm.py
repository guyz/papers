"""Additional trials with the GPU crossover chosen on the scaling inputs."""
import gzip,hashlib,json,os,statistics,sys,subprocess,tempfile
from pathlib import Path
here=Path(__file__).resolve().parent
bindir=Path(sys.argv[1]).resolve()
logs=Path(sys.argv[2]).resolve()
logs.mkdir(exist_ok=True,parents=True)
info=json.loads((here/'long'/'inputs.json').read_text())
with tempfile.TemporaryDirectory() as tmp:
    for log in (11,14):
        n=str(1<<log)
        data=info["prefixes"][n]
        raw=gzip.decompress((here/'long'/(n+'.bin.gz')).read_bytes())
        assert hashlib.sha256(raw).hexdigest()==data['sha256']
        f=Path(tmp)/(n+'.bin')
        f.write_bytes(raw)
        for mode in ('packed','square'):
            results=[]
            for batch in range(3):
                exe=bindir/(mode+str(log))
                opts=dict(os.environ,VECLIB_MAXIMUM_THREADS='1',GPU_CUT='10')
                for k in ('CPU_ONLY','CPU_ANSWER','GPU_TEST','GPU_GROUPS','GPU_THREADS'): opts.pop(k,None)
                trials=subprocess.check_output([str(exe),str(f),str(data['step']),'7'],
                    env=opts,cwd=here,text=True).replace(str(f),f.name)
                assert 'corruptions_rejected=10' in trials
                (logs/f'{mode}-{n}-{batch}.txt').write_text(trials)
                results.extend(dict(z.split('=') for z in line.split()) for line in trials.splitlines() if line.startswith('trial='))
            assert len(results)==21
            print(mode,n,'medians',*(f'{k}={statistics.median(float(x[k])for x in results):.5f}'for k in ('answer','tree','gkr','prove','verify')),flush=True)
