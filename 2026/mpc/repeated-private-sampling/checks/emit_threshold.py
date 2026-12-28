"""Emit the integer couplings for the kernel-checkable Lean certificate."""
from math import lcm
from threshold import F, desired, json, Path, product, t, verify_flow

ROOT = Path(__file__).parent

PRE = """import Std

/-! Finite integer couplings for the explicit repetition threshold formula.
Cells are indexed starting from zero in row-major order. Location values
are 765 times one plus the posterior bias, so every moment uses Nat. -/
namespace Threshold
set_option maxHeartbeats 15000000
set_option maxRecDepth 30000

abbrev Edge := Nat × Nat × Nat

def cell (g : List Nat) (i : Nat) := (g[i]?).getD 0

def moving (g : List Nat) (a : Bool) (i : Nat) :=
  if a then cell g (i/g.length) else cell g (i%g.length)

def fixed (q : Nat) (a : Bool) (i : Nat) :=
  if a then i%q else i/q

def incoming (L : List Edge) (i : Nat) :=
  (L.map fun e => if e.2.1 == i then e.2.2 else 0).sum

def outgoing (L : List Edge) (i : Nat) :=
  (L.map fun e => if e.1 == i then e.2.2 else 0).sum

def moment (g : List Nat) (a : Bool) (L : List Edge) (i : Nat) :=
  (L.map fun e => if e.1 == i then e.2.2 * moving g a e.2.1 else 0).sum

def check (g : List Nat) (o denom : Nat) (target : List Nat)
    (steps : List (List Edge)) : Bool :=
  let q := g.length
  let idx := List.range (q*q)
  let initial := [(o,o,denom)]
  let last := steps.getLast?.getD []
  denom > 0 && target.length == q*q && o < q*q &&
  moving g true o == 765 && moving g false o == 765 &&
  steps.zipIdx.all (fun e =>
    let a := e.2%2 == 0
    let before := if e.2 == 0 then initial else (steps[e.2-1]?).getD []
    (e.1.all fun t => t.1 < q*q && t.2.1 < q*q &&
       fixed q a t.1 == fixed q a t.2.1) &&
    idx.all (fun i => incoming before i == outgoing e.1 i &&
      moment g a e.1 i == incoming before i * moving g a i)) &&
  idx.all (fun i =>
    incoming last i + incoming last ((i%q)*q+i/q) == 2 * cell target i)

"""
def generate():
    text = PRE
    cert=json.loads((ROOT/'flows.json').read_text())
    for key, flows in cert.items():
        grid, stages=verify_flow(key,flows)
        cells=list(product(grid,repeat=2))
        output=desired(key)
        denom=lcm(*(v.denominator for s in stages for _,_,v in s),
                  *(v.denominator for v in output.values()))
        heights=[int((1+t(x))*765) for x in grid]
        assert all(F(h,765)==1+t(x) for h,x in zip(heights,grid))
        vals=[int(denom*output[p]) for p in cells]
        data=[[(i,j,int(v*denom)) for i,j,v in s] for s in stages]
        text+=f"def stages{key} : List (List Edge) := [\n  "
        text+=",\n  ".join("[\n    "+",\n    ".join(map(str,s))+"]" for s in data)+"]\n"
        text+=f"def target{key} : List Nat := {vals}\n"
        text+=f"theorem law{key} : stages{key}.length = {len(stages)} ∧\n    check {heights} {cells.index((0,0))} {denom} target{key} stages{key} = true := by decide +kernel\n"
        text+=f"#print axioms law{key}\n\n"
    return text+"end Threshold\n"

if __name__=='__main__':
    import sys
    path=ROOT/'Threshold.lean'
    source=generate()
    if '--write' in sys.argv:
        path.write_text(source)
    else:
        assert source==path.read_text()
        print("Checked the Lean inputs against the posterior laws and the exact couplings.")
