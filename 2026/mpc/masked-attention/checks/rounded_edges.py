"""Check the two public scale endpoints, extremes, a sparse histogram, and random inputs."""
from pathlib import Path
import os, subprocess, tempfile, random, sys
d=Path(__file__).resolve().parent
build=Path(sys.argv[1] if len(sys.argv)>1 else d/'build').resolve()
n=2048
rng=random.Random(30122026)
env=dict(os.environ,VECLIB_MAXIMUM_THREADS='1',GPU_TEST='1',GPU_CUT='10',GPU_GROUPS='1024',GPU_THREADS='128')
for key in ['CPU_ONLY','CPU_ANSWER']:
    env.pop(key,None)
f=bytes([127])*256
g=bytes([129])*256
cases=[
 ('zero',bytes(768*n),1/65536),
 ('balanced',g*(2*n)+(f+g)*(n//2),1/128),
 ('wide',f*n+(f+g)*(n//2)+g*n,1/128),
 ('one-high',g*n+g+f*(n-1)+(f+g)*(n//2),1/128),
 ('random',bytes(rng.randrange(-127,128)%256 for _ in range(768*n)),1/65536)
]
with tempfile.TemporaryDirectory() as tmp:
    path=Path(tmp)/'test.bin'
    for label,x,scale in cases:
        path.write_bytes(x)
        audit=subprocess.check_output([build/'rounded_audit11',path,str(scale)],cwd=d,env=env,text=True)
        print(label,audit.strip(),flush=True)
        t=subprocess.check_output([build/'rounded11',path,str(scale),'0'],cwd=d,env=env,text=True)
        assert 'identical_bytes=1' in t and 'corruptions_rejected=13' in t
        for line in t.splitlines():
            if line.startswith(('input=','identical_bytes=','corruptions_rejected=')):
                print(line.replace(str(path),path.name),flush=True)
