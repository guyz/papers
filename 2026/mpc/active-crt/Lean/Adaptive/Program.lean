module
public import Adaptive.Live
public import Adaptive.Authority
public import Adaptive.Population

/-!
# From an arithmetic program to the session machines

A wire index is a distance in the stack of previous answers followed
by input slots. Each output is an index in the final stack. Every
output gets a distinct copy instruction, including repeated outputs.
-/
@[expose] public section
noncomputable section
namespace CRTActive.Hybrid.Wire.Source
open Finset Protocol Signals Circuit Network
open scoped Classical

inductive Gate
| add (i j : ℕ)
| sub (i j : ℕ)
| mul (i j : ℕ)
| scale (i : ℕ) (a : ℤ)
| constant (a : ℤ)

def value (p : ℕ) (x : Wires) : Gate → ℤ
| .add i j => (x i + x j) % (p:ℤ)
| .sub i j => (x i - x j) % (p:ℤ)
| .mul i j => (x i * x j) % (p:ℤ)
| .scale i a => (x i * a) % (p:ℤ)
| .constant a => a % (p:ℤ)

def evaluate (p : ℕ) (x : Wires) : List Gate → Wires
| [] => x
| o::os => evaluate p (Circuit.push (value p x o) x) os

def result (p : ℕ) (x : Wires) (os : List Gate) (output : List ℕ) :=
  output.map fun i => evaluate p x os i % (p:ℤ)

def instruction (p : ℕ) : Gate → Instruction Unit
| .add i j => ⟨(),.plus i j,.literal 1,false⟩
| .sub i j => ⟨(),.minus i j,.literal 1,false⟩
| .mul i j => ⟨(),.wire i,.wire j,false⟩
| .scale i a => ⟨(),.wire i,.literal (a % (p:ℤ)),false⟩
| .constant a => ⟨(),.literal (a % (p:ℤ)),.literal 1,false⟩

def copies (n : ℕ) : List ℕ → Code Unit
| [] => []
| i::is => ⟨(),.wire (n+i),.literal 1,true⟩ :: copies (n+1) is

def raw (p : ℕ) (os : List Gate) (is : List ℕ) := os.map (instruction p) ++ copies 0 is

variable {p : ℕ}

theorem copiesLength (n : ℕ) (is : List ℕ) : (copies n is).length = is.length := by
  induction is generalizing n with
  | nil => rfl
  | cons i is ih => simp only [copies,List.length_cons,ih]

theorem length (p : ℕ) (os : List Gate) (is : List ℕ) :
    (raw p os is).length = os.length + is.length := by
  simp [raw,copiesLength]

theorem field (p : ℕ) (o : Gate) (x : Wires) :
    Gates.product (factors (instruction p o) x) % (p:ℤ) = value p x o := by
  cases o <;> simp [Gates.product,factors,instruction,Arg.read,value]
  rename_i i a
  rw [Int.mul_emod _ (a % (p:ℤ)),Int.emod_emod,← Int.mul_emod]

theorem readCopies (p n : ℕ) (x y : Wires) (is : List ℕ)
    (same : ∀ i, y (n+i) = x i) :
    Adapter.published (copies n is) (clear p y (copies n is)) =
      is.map fun i => x i % (p:ℤ) := by
  induction is generalizing n y with
  | nil => rfl
  | cons i is ih =>
    simp only [copies,Adapter.published,clear,ite_true,factors,Gates.product,Arg.read,
      mul_one,same,List.map_cons]
    congr 1
    apply ih
    intro j
    rw [show n+1+j = n+j+1 by omega]
    exact same j

theorem compiled (p : ℕ) (x : Wires) (os : List Gate) (is : List ℕ) :
    Adapter.published (raw p os is) (clear p x (raw p os is)) = result p x os is := by
  induction os generalizing x with
  | nil => exact readCopies p 0 x x is (by simp)
  | cons o os ih =>
    have hidden : (instruction p o).publish = false := by cases o <;> rfl
    simp only [raw,List.map_cons,List.cons_append,Adapter.published,clear,hidden,
      Bool.false_eq_true,ite_false,field]
    exact ih _

def bounded (p : ℕ) (o : Instruction Unit) :=
  Concrete.literal p o.left ∧ Concrete.literal p o.right

theorem limits (pos : 0 < p) (os : List Gate) (is : List ℕ) :
    ∀ o ∈ raw p os is, bounded p o := by
  have lt : (0:ℤ) < p := by exact_mod_cast pos
  have one : |(1:ℤ)| ≤ p := by rw [abs_one]; omega
  have rem (a : ℤ) : |a % (p:ℤ)| ≤ p := by
    rw [abs_of_nonneg (Int.emod_nonneg _ lt.ne')]
    exact (Int.emod_lt_of_pos a lt).le
  intro o ho
  rcases List.mem_append.mp ho with u | v
  · obtain ⟨g,_,rfl⟩ := List.mem_map.mp u
    cases g <;> simp only [bounded,instruction,Concrete.literal] <;> constructor <;> first | trivial | exact rem _
  · suffices ∀ n, o ∈ copies n is → bounded p o from this 0 v
    clear v ho
    induction is with
    | nil => simp [copies]
    | cons i is ih =>
      intro n hn
      rcases List.mem_cons.mp hn with e | rest
      · subst o
        exact ⟨trivial,one⟩
      exact ih _ rest


variable {J : Type} {h : ℕ}

def forget (o : Instruction J) : Instruction Unit :=
  ⟨(),o.left,o.right,o.publish⟩

theorem erase (p : ℕ) (x : Wires) (os : Code J) :
    Adapter.published os (clear p x os) =
      Adapter.published (os.map forget) (clear p x (os.map forget)) := by
  induction os generalizing x with
  | nil => rfl
  | cons o os ih =>
    simp only [List.map_cons,clear,Adapter.published,forget,factors,ih]

def label (os : Code Unit) (pos : 0 < h) (i : Fin os.length) :
    Fin (os.length ⌈/⌉ h) × Fin h :=
  (⟨i.val / h, (Nat.div_lt_iff_lt_mul pos).mpr (i.isLt.trans_le (by
    rw [Nat.mul_comm]
    exact (ceilDiv_le_iff_le_mul pos).mp le_rfl))⟩,⟨i.val % h,Nat.mod_lt _ pos⟩)

theorem idsUnique (os : Code Unit) (pos : 0 < h) : Function.Injective (label os pos) := by
  intro i j same
  have group : i.val / h = j.val / h := congrArg (fun z => z.1.val) same
  have row : i.val % h = j.val % h := congrArg (fun z => z.2.val) same
  apply Fin.ext
  exact (Nat.div_add_mod i.val h).symm.trans
    ((congrArg₂ (fun a b => h*a+b) group row).trans (Nat.div_add_mod j.val h))

def place (os : Code Unit) (pos : 0 < h) : Code (Fin (os.length ⌈/⌉ h) × Fin h) :=
  List.ofFn fun i : Fin os.length =>
    {key := label os pos i, left := (os.get i).left, right := (os.get i).right,
     publish := (os.get i).publish}

theorem placed (os : Code Unit) (pos : 0 < h) : (place os pos).map forget = os := by
  rw [place,List.map_ofFn]
  exact List.ofFn_get os

theorem nodup (os : Code Unit) (pos : 0 < h) :
    ((place os pos).map Instruction.key).Nodup := by
  rw [place,List.map_ofFn,List.nodup_ofFn]
  exact idsUnique os pos

theorem count (os : Code Unit) (pos : 0 < h) :
    (place os pos).length = os.length := by simp [place]

structure Program (lam : ℕ) where
  n : ℕ
  t : ℕ
  p : ℕ
  inputs : ℕ
  gates : List Gate
  output : List ℕ
  ε : ℝ
  c : ℕ
  β : ℕ → ℕ
  owner : ℕ → Fin n
  king : Fin n
  parties : 2 ≤ n
  positive : 0 < ε
  threshold : (t:ℝ) < (1/2-ε)*n
  prime : p.Prime
  security : 0 < lam
  large : 2^(lam + 2*n + 2*Nat.clog 2 (1+inputs+gates.length+output.length+2) + 40) < p
  primes : ∀ i ∈ range n, (β i).Prime
  distinct : Set.InjOn β (range n)
  different : ∀ i ∈ range n, p ≠ β i
  cap : ∀ i ∈ range n, β i ≤ 2^c

namespace Program
variable {lam : ℕ} (a : Program lam)
def N := 1+a.inputs+a.gates.length+a.output.length
def s := lam+2*a.n+2*Nat.clog 2 (a.N+2)+40
def ops := raw a.p a.gates a.output
abbrev groups := Fin (a.ops.length ⌈/⌉ (a.n-a.t))

theorem room : 0 < a.n-a.t := by
  have e := mul_nonneg a.positive.le (Nat.cast_nonneg (α := ℝ) a.n)
  have ht := a.threshold
  have : (a.t:ℝ) < a.n := by linarith
  exact Nat.sub_pos_of_lt (by exact_mod_cast this)

def design : Design a.groups lam where
  n := a.n
  t := a.t
  p := a.p
  inputs := a.inputs
  N := a.N
  s := a.s
  ε := a.ε
  c := a.c
  β := a.β
  owner := a.owner
  king := a.king
  code := place a.ops a.room
  parties := a.parties
  positive := a.positive
  threshold := a.threshold
  prime := a.prime
  bits := rfl
  large := a.large
  primes := a.primes
  distinct := a.distinct
  different := a.different
  cap := a.cap
  unique := nodup _ _
  literals o ho := by
    have present := List.mem_map_of_mem (f := forget) ho
    rw [placed] at present
    exact limits a.prime.pos a.gates a.output _ present
  size := by rw [count,ops,length,N]; omega
  groups := by rw [count,Fintype.card_fin]

theorem evaluation (x : Wires) :
    Adapter.published a.design.code (clear a.p x a.design.code) =
      result a.p x a.gates a.output := by
  rw [erase]
  change Adapter.published ((place a.ops a.room).map forget)
    (clear a.p x ((place a.ops a.room).map forget)) = _
  rw [placed]
  exact compiled _ _ _ _


theorem allHonest (x : Wires) (p : Payload a.groups) (w : Coins a.groups a.design.sizes a.s)
    (r : Spare lam a.s) :
    let c := a.design.protocol
    (extend (allCoins c lam) (real c a.king)).execute x
      (Honest.paddedDriver c p lam (Honest.schedule c)) (r,w) =
      .outcome (some (result a.p (c.normalize x) a.gates a.output)) := by
  intro c
  exact (Honest.designLive a.design w r x p).trans
    (congrArg (fun y => Notice.outcome (c := c) (some y)) (a.evaluation _))

theorem idealOutput {W : Type} (x : Wires) (w : Coins a.groups a.design.sizes a.s)
    (outside : Driver (Action a.groups a.design.sizes) (Notice a.design.protocol) W)
    (y : List ℤ) :
    let c := a.design.protocol
    let u := (outside.runState (ideal c a.king).step ((ideal c a.king).start x w)).1
    u.1.status = .stopped (some y) →
      ∃ f : Ideal.Deadline a.n, f.owner = a.owner ∧ u.2.1.record.lock = some f ∧
        y = result a.p (Ideal.effective f (c.normalize x)) a.gates a.output := by
  intro c u yes
  obtain ⟨f,owner,lock,_,pub⟩ := Authority.delivery c x a.king w outside y yes
  exact ⟨f,owner,lock,pub.trans (a.evaluation _)⟩

end Program

open Population CRTActive.Composition
attribute [local instance] Description.finite Description.dec
variable {m k lam : ℕ} {W : Type} (menu : Fin k → Program lam)
def descriptions (i : Fin k) := (menu i).design.describe

/-- Adaptive statistical emulation for programs with arithmetic gates
and a list of output indices. Neither the description, the row assignment,
the service transcript nor a simulator is supplied as a hypothesis. -/
theorem adaptiveUC (names : Names (descriptions menu) m)
    (ρ : Lottery) (env : ρ.Sample →
      Outside (descriptions menu) m (Answer (descriptions menu)) W)
    (test : W → Prop) [DecidablePred test] :
    |observation (b := worlds (descriptions menu) m) (ports := wirePorts (descriptions menu))
        (ft := fun _ => inferInstance) names (fun _ => .real) ρ env test -
      observation (b := worlds (descriptions menu) m) (ports := wirePorts (descriptions menu))
        (ft := fun _ => inferInstance) names (fun _ => .ideal) ρ env test| ≤
        (m:ℝ) * (1 / (2:ℝ)^lam) :=
  Population.operationalUC names ρ env test

end CRTActive.Hybrid.Wire.Source
