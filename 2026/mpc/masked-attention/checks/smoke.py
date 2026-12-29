"""End-to-end test of the integer relation and both layouts without downloading a model."""
import os
from pathlib import Path
import random
import subprocess
import sys
import tempfile

here=Path(__file__).resolve().parent
build=Path(sys.argv[1] if len(sys.argv)>1 else here/'build').resolve()
rng=random.Random(20513)
n=2048
d=256
env=dict(os.environ,VECLIB_MAXIMUM_THREADS='1',GPU_CUT='12',GPU_TEST='1')
env.pop('CPU_ONLY',None)
env.pop('CPU_ANSWER',None)
with tempfile.TemporaryDirectory() as tmp:
    f=Path(tmp)/'head.bin'
    data=bytes(rng.randint(-24,24)%256 for _ in range(3*n*d))
    f.write_bytes(data)
    for mode in ['packed','square']:
        subprocess.run([build/(mode+'11'),f,'0.0004','1'],cwd=here,env=env,check=True)
    subprocess.run([build/'audit',f,'0.0004','edges'],cwd=here,env=env,check=True)
    for case in range(3):
        full=bytes([127])*d
        negative=bytes([129])*d
        if case==0:
            f.write_bytes(bytes(3*n*d))
        else:
            f.write_bytes(full*n+(full+(negative if case==2 else full))*(n//2)+
                          (bytes([127,129])*(d//2))*n)
        subprocess.run([build/'packed11',f,str(1/128 if case else 1/65536),'0'],
                       cwd=here,env=env,check=True)
