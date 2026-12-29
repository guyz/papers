"""Local attention without a proof, using the same integer entries and score scales."""
from pathlib import Path
from statistics import median
import gzip,hashlib,json,random,time,sys
import numpy as np
import mlx.core as mx
root=Path(__file__).resolve().parent
print("MLX",mx.__version__,"NumPy",np.__version__,"device",mx.default_device(),flush=True)
assert mx.default_device()==mx.gpu
info=json.loads((root/"long/inputs.json").read_text())
rng=random.Random(1229)
def reference(q,k,v,a):
    # Independent blocked binary64 reference, with all masks applied explicitly.
    q,k,v=[x.astype(np.float64) for x in (q,k,v)]
    out=np.empty_like(q)
    for i in range(0,len(q),128):
        stop=i+128
        z=q[i:stop]@k[:stop].T
        z[np.arange(stop)[None,:]>np.arange(i,stop)[:,None]]=-np.inf
        z-=z.max(axis=1,keepdims=True)
        z*=a
        np.exp(z,out=z)
        z/=z.sum(axis=1,keepdims=True)
        out[i:stop]=z@v[:stop]
    return out
for length,meta in info["prefixes"].items():
    if "--long" in sys.argv and length!="16384":continue
    n=int(length);scale=meta["step"]
    raw=gzip.decompress((root/"long"/(length+".bin.gz")).read_bytes())
    assert hashlib.sha256(raw).hexdigest()==meta["sha256"]
    x=np.frombuffer(raw,dtype=np.int8).reshape(3,n,256)
    types={"fp32":mx.float32,"fp16":mx.float16,"explicit":mx.float32}
    if "--explicit" in sys.argv:types={"explicit":mx.float32}
    data={k:[mx.array(z[None,None]).astype(v) for z in x] for k,v in types.items()}
    for qkv in data.values():mx.eval(*qkv)
    tiles=[]
    for i in range(0,n,1024):
        j=i+1024
        mask=mx.arange(j)[None,:]<=mx.arange(i,j)[:,None]
        mx.eval(mask);tiles.append((i,j,mask))
    ys={};times={k:[] for k in data}
    for itr in range(-3,11):
        order=list(types);rng.shuffle(order)
        for k in order:
            start=time.perf_counter_ns()
            if k=="explicit":
                q,keys,v=data[k]
                blocks=[]
                for i,j,mask in tiles:
                    z=mx.matmul(q[:,:,i:j],keys[:,:,:j].swapaxes(-1,-2))
                    a=mx.softmax(mx.where(mask,z*scale,-mx.inf),axis=-1,precise=True)
                    blocks.append(mx.matmul(a,v[:,:,:j]))
                y=mx.concatenate(blocks,axis=-2)
            else:
                y=mx.fast.scaled_dot_product_attention(*data[k],scale=scale,mask="causal")
            mx.eval(y)
            ms=(time.perf_counter_ns()-start)/1.e6
            if itr>=0:times[k].append(ms)
            ys[k]=y
    ref=reference(*x,scale)
    for k in types:
        vals=np.array(ys[k]).reshape(n,256)
        err=float(np.abs(vals-ref).max())
        assert np.isfinite(err)
        print("n",n,k,"median_ms",median(times[k]),"max_error",err,"samples",times[k],flush=True)
