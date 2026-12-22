module
public import Adaptive.LocalStep

/-!
# Evaluating the senders' formulas on the retained rows

All messages in a parallel layer are reconstructed from replies through
its previous layer only. The verifier takes its challenge from the
public coin. Its two lists use the replies to both opening batches.
-/
@[expose] public section
noncomputable section
namespace CRTActive.Hybrid.Wire.Residues
open Finset Protocol Network Signals
open Concrete (roster)
open Alignment (view raw Legal Margins World)
open scoped Classical

variable {γ : Type} {d : Sizes Empty} {t s : ℕ} (c : Spec γ d t s)
  (x : Circuit.Wires) (w : Coins γ d s)
  {r u : Roster d} {h : Clock γ d t} {i : Fin d.n} {l : Log γ d}
  {b : Book γ d t s}

/-- A holder's only private operands are its own received columns
and its own sequence of reply messages. -/
structure Received (γ : Type) where
  personal : Exposed γ
  replies : List ℤ

def operands (e : Exposed γ) (mail : List (List ℤ)) : Received γ := ⟨e,unpack mail⟩

def received (l : Log γ d) (i : Fin d.n) :=
  operands (files c x w l i) (l.mail.map fun f => f i)

def ordinary (e : Received γ) (os : Code (K γ d t)) :=
  line e.replies c.code.length os

def auxiliary (e : Received γ) := line e.replies 0 c.code

def pair (e : Received γ) : Diff (K γ d t) :=
  fun k => (line e.replies (2*c.code.length) c.code k,
    line e.replies (3*c.code.length) c.code k)

def pendingRows (e : Received γ) (a : ℕ) :=
  pending a (ordinary c e c.code) (dealer e.personal) (input d e.personal) c.code

def products (e : Received γ) (j : ℕ) :=
  ((main (ordinary c e (c.code.take j)) (dealer e.personal) (input d e.personal) c.code).take
    (available c.code j)).drop j

def toKing (e : Received γ) (a : ℕ) : Job γ d t → List ℤ
  | .auxiliary => Signals.aux (dealer e.personal) c.code
  | .layer j _ => products c e j
  | .differences => Adapter.openings c.code (pendingRows c e a)

def early (e : Received γ) (a : ℕ) :=
  Adapter.concatenate (Adapter.differences (pair c e) c.code (pendingRows c e a))

def late (e : Received γ) (a : ℕ) :=
  residuals (pair c e) a (ordinary c e c.code) (auxiliary c e) (dealer e.personal) c.code

def terminal (e : Received γ) :=
  Adapter.published c.code (Signals.actual (ordinary c e c.code) (dealer e.personal) c.code)

theorem previous {a : Batch γ d t} {os : Code (K γ d t)} {tail : List ℤ}
    (good : stores c l i (prefixRows c a os ++ tail))
    (o : Instruction (K γ d t)) (mem : o ∈ os) :
    (ordinary c (received c x w l i) os o.key : ZMod (c.pub.q i.val)) =
      (a.z o.key : ZMod (c.pub.q i.val)) := by
  have eq := good.2
  rw [prefixRows,List.append_assoc] at eq
  exact inBlock eq (by simp [block]) o mem

theorem previousAt {a : Batch γ d t} {os : Code (K γ d t)}
    (good : stores c l i (prefixRows c a os))
    (o : Instruction (K γ d t)) (mem : o ∈ os) :
    (ordinary c (received c x w l i) os o.key : ZMod (c.pub.q i.val)) =
      (a.z o.key : ZMod (c.pub.q i.val)) :=
  previous c x w (tail := []) (by simpa using good) o mem

theorem forKing (j : Job γ d t) (atJob : Alignment.jobAt c h j)
    (good : job c x w l i h.data j) :
    Adapter.image (c.pub.q i.val) (toKing c (received c x w l i) (Nat.ofBits w.1) j) =
    Adapter.image (c.pub.q i.val) (kingData c (view c x w r h) j) := by
  cases j with
  | auxiliary =>
    obtain ⟨m,rfl⟩ := atJob
    exact Adapter.auxEqual (os := c.code) (fun o _ => good.1 o.key)
  | layer j z =>
    obtain ⟨a,rfl,_,_⟩ := atJob
    have eq := Adapter.mainEqual good.inputs (os := c.code) (fun o _ => good.masks o.key)
      j (previousAt c x w good.kings)
    change Adapter.image _ ((_ : List ℤ).drop j) = Adapter.image _ ((_ : List ℤ).drop j)
    rw [Adapter.image,List.map_drop,Adapter.image,List.map_drop]
    exact congrArg (List.drop j) eq
  | differences =>
    obtain ⟨a,rfl⟩ := atJob
    let e := received c x w l i
    have terms : ∀ o ∈ c.code, Adapter.Equations (c.pub.q i.val) o
        (ordinary c e c.code) (fun _ => 0) (fun _ => (0,0)) (dealer e.personal)
        a.z (fun _ => 0) (fun _ => (0,0)) (c.masks a.mask (deck w)) := by
      intro o ho
      exact ⟨good.masks o.key,previousAt c x w good.kings o ho,rfl,rfl,rfl⟩
    rw [toKing,kingData,Adapter.openings,Adapter.openings,Adapter.mapConcat,Adapter.mapConcat]
    exact congrArg Adapter.concatenate (Adapter.checksEqual good.inputs terms (Nat.ofBits w.1)).1

theorem equations {a : Batch γ d t} {de : Diff (K γ d t)}
    (good : differences c x w l i a de) :
    let e := received c x w l i
    ∀ o ∈ c.code, Adapter.Equations (c.pub.q i.val) o
      (ordinary c e c.code) (auxiliary c e) (pair c e) (dealer e.personal)
      a.z a.c de (c.masks a.mask (deck w)) := by
  intro e o ho
  have eq := good.kings.2
  rw [lastRows] at eq
  refine ⟨good.masks o.key,previous c x w good.kings o ho,?_,?_,?_⟩
  · rw [prefixRows,List.append_assoc] at eq
    exact inBlock (left := []) (by exact eq) rfl o ho
  · exact inBlock eq (by simp [prefixRows,block,two_mul]) o ho
  · let first := block c.code (fun k => (de k).1)
    let second := block c.code (fun k => (de k).2)
    have half : Adapter.image (c.pub.q i.val) (answers l.mail i) =
        Adapter.image (c.pub.q i.val) ((prefixRows c a c.code ++ first) ++ (second ++ [])) := by
      rw [List.append_nil,List.append_assoc]
      exact eq
    exact inBlock (left := prefixRows c a c.code ++ first)
      (z := fun k => (de k).2) (right := []) half
      (by simp [prefixRows,first,block]; omega) o ho

theorem bothChecks {a : Batch γ d t} {de : Diff (K γ d t)}
    (good : differences c x w l i a de) :
    let e := received c x w l i
    let q := c.pub.q i.val
    Adapter.image q (early c e (Nat.ofBits w.1)) =
      Adapter.image q (Alignment.earlyRows c x w a de) ∧
    Adapter.image q (late c e (Nat.ofBits w.1)) =
      Adapter.image q (Alignment.lateRows c x w a de) := by
  intro e q
  have eq := Adapter.checksEqual good.inputs (equations c x w good) (Nat.ofBits w.1)
  refine ⟨?_,eq.2⟩
  rw [early,Alignment.earlyRows,Adapter.mapConcat,Adapter.mapConcat]
  exact congrArg Adapter.concatenate eq.1

theorem terminalRows {a : Batch γ d t} {de : Diff (K γ d t)}
    (good : differences c x w l i a de) :
    Adapter.image (c.pub.q i.val) (terminal c (received c x w l i)) =
      Adapter.image (c.pub.q i.val)
        (Adapter.published c.code (c.released x a (deck w) univ)) := by
  let e := received c x w l i
  simp only [Spec.released,ite_true,terminal]
  suffices ∀ os : Code (K γ d t), os ⊆ c.code →
    Adapter.image (c.pub.q i.val)
      (Adapter.published os (Signals.actual (ordinary c e c.code) (dealer e.personal) os)) =
    Adapter.image (c.pub.q i.val)
      (Adapter.published os (Signals.actual a.z (c.masks a.mask (deck w)) os))
    from this c.code (List.Subset.refl _)
  intro os
  induction os with
  | nil => exact fun _ => rfl
  | cons o os ih =>
    intro sub
    have terms := equations c x w good o (sub List.mem_cons_self)
    have tail := ih (fun _ m => sub (List.mem_cons_of_mem _ m))
    have head : (Gates.output (ordinary c e c.code o.key) (dealer e.personal o.key) :
        ZMod (c.pub.q i.val)) =
        (Gates.output (a.z o.key) (c.masks a.mask (deck w) o.key) : ZMod (c.pub.q i.val)) := by
      rw [Gates.output,Gates.output,Int.cast_sub,Int.cast_sub]
      exact congrArg₂ (· - ·) terms.ordinary (terms.mask 0)
    simp only [Signals.actual,List.map_cons,Adapter.published]
    split
    · exact congrArg₂ List.cons head tail
    · exact tail


/-- Local payloads for arithmetic sends. The layer position and public
coin are sufficient to choose the formulas. The king's private row and
the reconstructed differences in the controller are ignored. -/
def emit (e : Received γ) (coin : ℕ) : Stage γ d t → List ℤ
  | .openToKing j => toKing c e coin j
  | .prelim _ => early c e coin
  | .residual => late c e coin
  | .release => terminal c e
  | _ => []

def canonical (v : View γ d s) : Stage γ d t → List ℤ
  | .openToKing j => kingData c v j
  | .prelim de => Adapter.concatenate (Adapter.differences de c.code v.2.pre)
  | .residual => v.2.last
  | .release => Adapter.published c.code v.2.released
  | _ => []

def publicCoin (v : View γ d s) := (v.2.bits.map Nat.ofBits).getD 0

def localRows (l : Log γ d) (coin : ℕ) (a : Stage γ d t) : Adapter.Columns :=
  fun k => if hk : k < d.n then emit c (received c x w l ⟨k,hk⟩) coin a else []

def same (r : Roster d) (cols : Adapter.Columns) (zs : List ℤ) :=
  ∀ j ∈ (snapshot r).honest, Adapter.image (c.pub.q j) (cols j) = Adapter.image (c.pub.q j) zs

theorem shares {a : Stage γ d t} (current : Alignment.ready c x w r h a)
    (good : ∀ i : Fin d.n, i ∉ r → ready c x w l i h a) :
    let v := view c x w r h
    same c r (localRows c x w l (publicCoin v) a) (canonical c v a) := by
  intro v j hj
  have bounded := mem_range.mp (mem_sdiff.mp hj).1
  let k : Fin d.n := ⟨j,bounded⟩
  have live := good k (fun e => (mem_sdiff.mp hj).2 (Concrete.mem_roster.mpr e))
  rw [localRows,dite_eq_left bounded]
  have sync := current.2
  cases a with
  | openToKing job =>
    have eq := forKing c x w (r := r) job sync live
    cases job with
    | auxiliary | layer => exact eq
    | differences =>
      obtain ⟨a,rfl⟩ := sync
      exact eq
  | prelim de =>
    obtain ⟨⟨a,rfl⟩,_⟩ := sync
    exact (bothChecks c x w (a := a) (de := de) live).1
  | residual =>
    obtain ⟨a,de,rfl⟩ := sync
    exact (bothChecks c x w (a := a) (de := de) live).2
  | release =>
    obtain ⟨a,de,rfl⟩ := sync
    exact terminalRows c x w (a := a) (de := de) live
  | _ => rfl

variable {cols : Adapter.Columns} {zs : List ℤ}

theorem same.atHolder (eq : same c r cols zs) (live : i ∉ r) :
    (cols i.val).length = zs.length ∧
    ∀ j : ℕ, Adapter.readAt (cols i.val) j % (c.pub.q i.val:ℤ) =
      Adapter.readAt zs j % (c.pub.q i.val:ℤ) := by
  have here := eq _ (enrolled live)
  constructor
  · simpa only [Adapter.image,List.length_map] using congrArg List.length here
  · intro j
    exact (ZMod.intCast_eq_intCast_iff ..).mp (Adapter.readImage here j)

def batches (r : Roster d) (cols : Adapter.Columns) (n : ℕ) :=
  (List.range (Adapter.blocks t n d)).map
    (Adapter.test c ⟨fun _ => snapshot r,fun _ => false⟩ cols)

theorem verifier (eq : same c r cols zs) :
    zeroChecks c r zs = batches c r cols zs.length := by
  apply List.map_congr_left
  intro j hj
  exact (Adapter.testLeak c (cols := cols)
    (U := ⟨fun _ => snapshot r,fun _ => false⟩)
    (zs := zs) (fun _ _ => eq) (List.mem_range.mp hj)).symm

def collect (r : Roster d) (cols : Adapter.Columns) (p : Payload γ) : Frames :=
  fun j => Adapter.gathered (snapshot r) (p.king j) cols j

theorem collectPacket (eq : same c r cols zs) (p : Payload γ) (j : ℕ) (k : ℕ) :
    gather zs r p j k % (c.pub.q k:ℤ) =
      collect r cols p j k % (c.pub.q k:ℤ) := by
  by_cases present : k ∈ (snapshot r).honest
  · simp only [gather,collect,Adapter.gathered,ite_eq_left present]
    exact ((ZMod.intCast_eq_intCast_iff ..).mp (Adapter.readImage (eq _ present) j)).symm
  · simp only [gather,collect,Adapter.gathered,ite_eq_right present]

theorem toKingMail (eq : same c r cols zs) (king : Fin d.n) (p : Payload γ) :
    inKing c king zs.length (gather zs r p) = inKing c king zs.length (collect r cols p) := by
  funext i
  rw [inKing,inKing]
  split
  · simp only [collectPacket c eq]
  · simp only [coords,List.map_map,Function.comp_def,collectPacket c eq]

def outputPackets (r : Roster d) (cols : Adapter.Columns) (n : ℕ) (p : Payload γ) : Inbox d :=
  fun i => (List.range n).flatMap fun j => (List.range d.n).map fun k =>
    (if k ∈ roster r then p.terminal i.val j k else Adapter.readAt (cols k) j) %
      (c.pub.q k : ℤ)

theorem outputMail (eq : same c r cols zs) (p : Payload γ) :
    receive c r zs p = outputPackets c r cols zs.length p := by
  funext i
  rw [receive,outputPackets]
  apply List.flatMap_congr
  intro j _
  apply List.map_congr_left
  intro k hk
  unfold terminalPackets
  split
  · rfl
  · rename_i outside
    exact ((ZMod.intCast_eq_intCast_iff ..).mp
      (Adapter.readImage (eq k (mem_sdiff.mpr ⟨hk,outside⟩)) j)).symm

end CRTActive.Hybrid.Wire.Residues
