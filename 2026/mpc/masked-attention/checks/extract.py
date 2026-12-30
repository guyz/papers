"""Optional extraction of the first Qwen3.5 full-attention head on an unused text segment."""
import os,sys,gzip,json,hashlib
from pathlib import Path
os.environ["HF_HUB_OFFLINE"]="1"
os.environ["TOKENIZERS_PARALLELISM"]="false"
import numpy as np
import torch,transformers,pyarrow
import pyarrow.parquet as pq
from transformers import AutoTokenizer,Qwen3_5ForCausalLM
from transformers.models.qwen3_5 import modeling_qwen3_5 as qwen
from safetensors import safe_open

root=Path(os.getenv("HF_HUB_CACHE",Path.home()/".cache/huggingface/hub"))
checkpoint=root/"models--Qwen--Qwen3.5-0.8B/snapshots/2fc06364715b967f1860aea9cf38778875588b17"
corpus=root/"datasets--Salesforce--wikitext/snapshots/b08601e04326c79dfdd32d625aee71d232d685c3/wikitext-2-raw-v1/test-00000-of-00001.parquet"
here=Path(__file__).resolve().parent
out=here/"long";out.mkdir(exist_ok=True)
torch.set_num_threads(6)
print("versions",torch.__version__,np.__version__,transformers.__version__,pyarrow.__version__,flush=True)
tokenizer=AutoTokenizer.from_pretrained(checkpoint,local_files_only=True)
sample="\n\n".join(pq.read_table(corpus,columns=["text"])["text"].to_pylist())
tokens=tokenizer(sample,return_tensors="pt",add_special_tokens=False).input_ids
# Blocks 2 to 4 and 6 to 8 were unused by the earlier sweep.
# Use a contiguous block after 121 if available. Otherwise take the final 16k tokens.
length=16384
start=122*2048 if tokens.numel()>=122*2048+length else tokens.numel()-length
print("tokens",tokens.numel(),"segment",start,start+length,flush=True)
model=Qwen3_5ForCausalLM.from_pretrained(checkpoint,local_files_only=True,dtype=torch.float32,
                                       attn_implementation="eager").eval()
with safe_open(next(checkpoint.glob("*.safetensors")),framework="pt") as f:
    for name,param in model.model.named_parameters():
        assert torch.equal(param,f.get_tensor("model.language_model."+name).float()),name
class GotHead(Exception):pass
saved=[]
def capture(layer,query,key,value,*args,**kwargs):
    if layer.layer_idx!=target:
        return old(layer,query,key,value,*args,**kwargs)
    for x,idx in zip((query,key,value),(head,head//4,head//4)):
        saved.append(x[0,idx].detach().float().numpy().copy())
    raise GotHead
old=qwen.eager_attention_forward
qwen.eager_attention_forward=capture
if "--segments" in sys.argv:
    target_dir=Path(sys.argv[sys.argv.index("--segments")+1]).resolve()
    target_dir.mkdir(exist_ok=True,parents=True)
    target=3
    meta={}
    for i in range(10):
        start=16384*i
        head=i%8
        saved.clear()
        try:
            with torch.inference_mode():
                model.model(input_ids=tokens[:,start:start+16384],use_cache=False)
        except GotHead:
            pass
        assert len(saved)==3 and all(x.shape==(16384,256) for x in saved)
        data=[x.astype(float) for x in saved]
        scales=[float(np.abs(x).max()/127) for x in data]
        blob=b"".join(np.rint(x/scale).astype(np.int8).tobytes() for x,scale in zip(data,scales))
        name=f"s{start}h{head}"
        digest=hashlib.sha256(blob).hexdigest()
        meta[name]=dict(start=start,layer=3,head=head,scales=scales,
                        step=scales[0]*scales[1]/16,sha256=digest)
        (target_dir/(name+".bin.gz")).write_bytes(gzip.compress(blob,compresslevel=3,mtime=0))
        print(name,meta[name]["step"],digest,flush=True)
    qwen.eager_attention_forward=old
    (target_dir/"heads.json").write_text(json.dumps(meta,indent=2)+"\n")
    sys.exit(0)
heads=json.loads((here/'heads.json').read_text())
if '--long-only' not in sys.argv:
    folder=here/'fixtures'
    folder.mkdir(exist_ok=True)
    for tag,meta in heads.items():
        off=2048*meta['block']
        target,head=meta['layer'],meta['head']
        saved.clear()
        try:
            with torch.inference_mode():model.model(input_ids=tokens[:,off:off+2048],use_cache=False)
        except GotHead:pass
        assert len(saved)==3
        act=[a.astype(float)for a in saved]
        scales=[float(np.abs(a).max()/127)for a in act]
        blob=b"".join(np.rint(a/scale).astype(np.int8).tobytes()for a,scale in zip(act,scales))
        digest=hashlib.sha256(blob).hexdigest()
        print(tag,digest,flush=True)
        assert digest==meta['sha256'] and scales[0]*scales[1]/16==meta['step']
        (folder/(tag+'.bin.gz')).write_bytes(gzip.compress(blob,compresslevel=4,mtime=0))
if '--heads-only' in sys.argv:
    qwen.eager_attention_forward=old
    sys.exit(0)
target,head=3,0
saved.clear()
expected=json.loads((out/'inputs.json').read_text())
try:
    with torch.inference_mode():model.model(input_ids=tokens[:,start:start+length],use_cache=False)
except GotHead:pass
finally:qwen.eager_attention_forward=old
assert len(saved)==3
meta={"start":start,"length":length,"layer":3,"query_head":0,"kv_head":0,"prefixes":{}}
for n in [2048,4096,8192,16384]:
    rows=[];scales=[]
    for a in saved:
        x=a[:n].astype(float)
        assert x.shape==(n,256)
        scale=float(np.abs(x).max()/127)
        scales.append(scale)
        rows.append(np.rint(x/scale).astype(np.int8))
    blob=b"".join(x.tobytes() for x in rows)
    item={"scales":scales,"step":scales[0]*scales[1]/16,"sha256":hashlib.sha256(blob).hexdigest()}
    assert expected["prefixes"][str(n)]==item
    meta["prefixes"][str(n)]=item
    (out/f"{n}.bin.gz").write_bytes(gzip.compress(blob,compresslevel=4,mtime=0))
    print(n,item,flush=True)
assert meta==expected
