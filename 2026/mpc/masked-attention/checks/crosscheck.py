"""Compare Metal threadgroup sizes and reductions, keeping the proof unchanged."""
import gzip,hashlib,json,os,subprocess,sys,tempfile
from pathlib import Path
from statistics import median
from random import Random
root=Path(__file__).parent
exe=Path(sys.argv[1]).resolve()
out=Path(sys.argv[2]).resolve()
out.mkdir(exist_ok=True, parents=True)
n=16384
meta=json.loads((root/'long/inputs.json').read_text())['prefixes'][str(n)]
rng=Random(1717)
raw=gzip.decompress((root/'long'/f'{n}.bin.gz').read_bytes())
assert hashlib.sha256(raw).hexdigest()==meta['sha256']
with tempfile.TemporaryDirectory() as d:
    f=Path(d)/f'{n}.bin'
    f.write_bytes(raw)
    sample={1024:[],4096:[]}
    settings=[(128,g)for g in [1024,4096]]*4
    rng.shuffle(settings)
    for trial,(threads,groups) in enumerate(settings):
        env=dict(os.environ,VECLIB_MAXIMUM_THREADS='1',GPU_CUT='10',GPU_GROUPS=str(groups),GPU_THREADS=str(threads))
        for key in ('CPU_ONLY','CPU_ANSWER','GPU_TEST'):
            env.pop(key, None)
        log=subprocess.check_output([exe,f,str(meta['step']),'5'],cwd=root,text=True,env=env).replace(str(f),f.name)
        (out/f'{trial}-{threads}-{groups}.txt').write_text(log)
        rows=[dict(item.split('=')for item in line.split())for line in log.splitlines()if line.startswith('trial=')]
        assert len(rows)==5 and 'corruptions_rejected=10' in log
        sample[groups].extend(rows)
        print(threads,groups,*('%.3f'%median(float(t[k])for t in rows)for k in ('answer','histogram','tree','gkr','prove','verify')),flush=True)

    for group,rows in sample.items():
        print(group,'over',len(rows),'trials',*(f'{k}={median(float(r[k]) for r in rows):.3f}' for k in ('prove','answer','gkr','verify')))
