module
public import Adaptive.Design
public import Adaptive.Veto

/-!
# Honest execution at the CRT parameters

The large CRT product is needed at the king, even when no party is
corrupt. The holder bounds used for active security have a smaller
scale. We first obtain both from the public construction.
-/
@[expose] public section
noncomputable section
namespace CRTActive.Hybrid.Wire.Honest
open Finset Protocol Signals Gates
open Concrete (level)
open HybridCalls (Agree Offer Packet)
open scoped Classical

variable {γ : Type} {d : Sizes Empty} {t s : ℕ} (c : Spec γ d t s)

def Full : Prop := (d.R:ℤ)^2 * level d ^128 < (Checks.modulus c.pub.q (range d.n):ℤ)

theorem full {lam} [Fintype γ] (a : Design γ lam) : Full a.protocol := by
  have hn := a.parties
  have hB : 0 < a.B := by have := a.bits; unfold Design.B Parameters.budgetBits; omega
  have gap := Parameters.crtGap (β:=a.β) (T:=∅) (n:=a.n) (t:=a.t) (B:=a.B) (c:=a.c)
    (by omega) hB a.positive a.threshold (fun i hi => ⟨(a.primes i hi).one_lt,a.cap i hi⟩)
    (empty_subset _) (by simp)
  change ((2^(a.t*a.w) : ℕ) : ℤ)^2 * ((2^a.B:ℕ):ℤ)^128 <
    (Checks.modulus (Parameters.primePower a.β a.w) (range a.n):ℤ)
  exact_mod_cast gap.2.2

def reduce (z : ℤ) := Adapter.reduce c (fun _ => z)

theorem small (z : ℤ) : HybridCost.accepts c.pub.p (reduce c z) :=
  HybridCost.honestReply (by exact_mod_cast c.pub.pos) (by exact_mod_cast c.pub.odd) _

theorem reduceEq {z : ℤ} (h : |z| ≤ d.R * level d ^25) :
    reduce c z = Masks.centered c.pub.p z := by
  unfold reduce Adapter.reduce
  rw [Checks.decodeUnique c.pub.valid _
    (Parameters.centeredSmall c.params.r0 c.params.l c.params.gap h (by decide))
    (fun _ _ => rfl)]

variable (w : Coins γ d s)

def rows := c.masks (blankDeal γ) (deck w)

theorem clean : Spec.LegalMask (d:=d) (∅ : Roster d) (blankDeal γ) :=
  ⟨empty_subset _, by intro j i hi; contradiction⟩

theorem high (j : γ) (i : ℕ) (hi : i < d.n) :
    let a := (deck w).gate j
    |a.main.2 i| ≤ (d.R:ℤ)^2 * level d ^64 ∧
    |a.aux.2 i| ≤ (d.R:ℤ)^2 * level d ^64 := by
  simp only [deck,Slots.unpack,Slots.extend,dite_eq_left hi]
  constructor
  · simpa only [rad,Slots.radius,Int.natCast_mul,Int.natCast_pow,level]
      using Concrete.slotBound w (.inl (j,⟨i,hi⟩,1))
  · simpa only [rad,Slots.radius,Int.natCast_mul,Int.natCast_pow,level]
      using Concrete.slotBound w (.inl (j,⟨i,hi⟩,5))

theorem mainEq (gap : Full c) (k : K γ d t) (v : Factors)
    (hx : |v.x| ≤ d.R * level d ^18) (hy : |v.y| ≤ d.R * level d ^18) :
    output (reduce c (mainMessage v (rows c w k))) (rows c w k) ≡
      product v [ZMOD (c.pub.p:ℤ)] := by
  have h := Parameters.honestProduct c.pub.valid c.params.r c.params.l
    (show |(c.pub.p:ℤ)| ≤ level d by simpa using (Adapter.arithmetic c).2)
    gap c.params.growth (k.2.isLt.trans_le (Nat.sub_le _ _))
    (hx.trans (c.params.increase (by decide))) (hy.trans (c.params.increase (by decide)))
    ((deck w).gate k.1).main
    (fun i hi => (Concrete.physicalRaw w k.1 i hi).1.trans (c.params.increase (by decide)))
    (fun i hi => (high w k.1 i hi).1) _ (fun _ _ => rfl)
  simpa only [output,reduce,Adapter.reduce,mainMessage,product,rows,Spec.masks,Concrete.table,
    Concrete.moments,Concrete.sent,Spec.frame,beginning,blankDeal,notMem_empty,ite_false,
    distributions] using h

theorem auxEq (gap : Full c) (k : K γ d t) :
    auxOutput (reduce c (auxMessage (rows c w k))) (rows c w k) ≡
      (rows c w k).a * (rows c w k).b [ZMOD (c.pub.p:ℤ)] := by
  have b := Adapter.boundedMasks c clean w k
  have h := Parameters.honestProduct c.pub.valid c.params.r c.params.l
    (show |(c.pub.p:ℤ)| ≤ level d by simpa using (Adapter.arithmetic c).2)
    gap c.params.growth (k.2.isLt.trans_le (Nat.sub_le _ _))
    b.a b.b ((deck w).gate k.1).aux
    (fun i hi => (Concrete.physicalRaw w k.1 i hi).2.2.2)
    (fun i hi => (high w k.1 i hi).2) _ (fun _ _ => rfl)
  simpa only [auxOutput,reduce,Adapter.reduce,auxMessage,rows,Spec.masks,Concrete.table,
    Concrete.moments,Concrete.sent,Spec.frame,beginning,blankDeal,notMem_empty,ite_false,
    distributions] using h

/-! ## Computing the king's replies

A row appearing in the code has exactly one value. The unallocated
keys retain the initial zero value. The recursion produces replies
for a whole code, giving a common reference even when the schedule
opens several products in one step. -/

abbrev Key (γ : Type) (d : Sizes Empty) (t : ℕ) := K γ d t

variable {z : Row (K γ d t)} {de : Diff (K γ d t)} {y : Circuit.Wires}
  {os : Code (K γ d t)}

def zAt (o : Instruction (K γ d t)) (y : Circuit.Wires) :=
  reduce c (mainMessage (factors o y) (rows c w o.key))

def auxAt (k : K γ d t) := reduce c (auxMessage (rows c w k))

def deAt (o : Instruction (K γ d t)) (y : Circuit.Wires) :=
  (reduce c (sx (Nat.ofBits w.1) (factors o y) (rows c w o.key)),
   reduce c (sy (factors o y) (rows c w o.key)))

def Links (z : Row (K γ d t)) (de : Diff (K γ d t)) (y : Circuit.Wires) :
    Code (K γ d t) → Prop
| [] => True
| o::os => z o.key = zAt c w o y ∧ de o.key = deAt c w o y ∧
    Links z de (Signals.next z (rows c w) o y) os

theorem congruent {z' : Row (K γ d t)} {de' : Diff (K γ d t)}
    (ok : Links c w z de y os)
    (same : ∀ o ∈ os, z' o.key = z o.key ∧ de' o.key = de o.key) :
    Links c w z' de' y os := by
  induction os generalizing y with
  | nil => trivial
  | cons o os ih =>
    rw [Links] at ok ⊢
    obtain ⟨a,b⟩ := same o List.mem_cons_self
    have eq : Signals.next z' (rows c w) o y = Signals.next z (rows c w) o y := by
      rw [Signals.next,Signals.next,a]
    rw [eq]
    exact ⟨a.trans ok.1,b.trans ok.2.1,ih ok.2.2
      (fun o ho => same o (List.mem_cons_of_mem _ ho))⟩

theorem build (unique : (os.map Instruction.key).Nodup) (y : Circuit.Wires) :
    ∃ z de, c.Small z ∧ c.Pair de ∧ Links c w z de y os ∧
      ∀ k ∉ os.map Instruction.key, z k = 0 ∧ de k = (0,0) := by
  induction os generalizing y with
  | nil => exact ⟨fun _ => 0,fun _ => (0,0),c.zero,fun k => ⟨c.zero k,c.zero k⟩,
      trivial,fun _ _ => ⟨rfl,rfl⟩⟩
  | cons o os ih =>
    rw [List.map_cons,List.nodup_cons] at unique
    obtain ⟨z,de,hz,hd,link,unused⟩ := ih unique.2
      (Circuit.push (output (zAt c w o y) (rows c w o.key)) y)
    let zz := fun k => if k = o.key then zAt c w o y else z k
    let dd := fun k => if k = o.key then deAt c w o y else de k
    refine ⟨zz,dd,?_,?_,?_,?_⟩
    · intro k
      by_cases h : k = o.key
      · simpa only [zz,ite_eq_left h] using (show HybridCost.accepts c.pub.p
          (zAt c w o y) from small _ _)
      · simpa only [zz,ite_eq_right h] using hz k
    · intro k
      dsimp only [dd]
      split
      · exact ⟨small _ _,small _ _⟩
      · exact hd k
    · rw [Links]
      have a : zz o.key = zAt c w o y := by simp [zz]
      refine ⟨a,by simp [dd],?_⟩
      rw [Signals.next,a]
      apply congruent c w link
      intro i hi
      have h : i.key ≠ o.key := fun eq => unique.1 (List.mem_map.mpr ⟨i,hi,eq⟩)
      simp [zz,dd,h]
    · intro k hk
      simp only [List.map_cons,List.mem_cons,not_or] at hk
      simpa only [zz,dd,ite_eq_right hk.1] using unused k hk.2

def auxiliary (k : K γ d t) := if k ∈ ids c.code then auxAt c w k else 0

theorem auxiliarySmall : c.Small (auxiliary c w) := by
  intro k
  rw [auxiliary]
  split
  · exact small _ _
  · exact c.zero k

theorem auxiliaryAt {o : Instruction (K γ d t)} (h : o ∈ c.code) :
    auxiliary c w o.key = auxAt c w o.key :=
  ite_eq_left (List.mem_map.mpr ⟨o,h,rfl⟩)

theorem honest (gap : Full c) (hz : c.Small z) (hd : c.Pair de)
    (link : Links c w z de y os) (sub : os ⊆ c.code)
    (wire : ∀ i, |y i| ≤ (d.R:ℤ)*level d^16) (ans : List ℤ) :
    Circuit.correct c.pub.p y (Circuit.load (layout z (auxiliary c w)
      (.release (Nat.ofBits w.1) de ans) os) (rows c w)) ∧
    passed c.pub.p (Adapter.differences de os
      (pending (Nat.ofBits w.1) z (rows c w) y os)) ∧
    passed c.pub.p (residuals de (Nat.ofBits w.1) z (auxiliary c w) (rows c w) os) := by
  induction os generalizing y ans with
  | nil => simp [Circuit.load,layout,Circuit.correct,passed,Adapter.differences,residuals]
  | cons o os ih =>
    rw [Links] at link
    have mem := sub List.mem_cons_self
    have lit := c.literals o mem
    have ar := Adapter.arithmetic c
    have hx := Concrete.argBound c.params.r ar.1 y wire o.left lit.1
    have hy := Concrete.argBound c.params.r ar.1 y wire o.right lit.2
    have m := Adapter.boundedMasks c clean w o.key
    have coin : |(Nat.ofBits w.1:ℤ)| ≤ level d := by
      rw [abs_of_nonneg (by positivity)]
      exact le_trans (by exact_mod_cast (Nat.ofBits_lt_two_pow w.1).le) c.params.bits
    have growth : Parameters.Growth d.R (level d) (factors o y) (rows c w o.key)
        (Nat.ofBits w.1) (de o.key).1 (de o.key).2 (z o.key) (auxiliary c w o.key) :=
      Parameters.growthTable c.params.r c.params.l hx hy m.u m.a m.b m.aux coin
        (HybridCost.replySlack ar.1 ar.2 (hd o.key).1).2
        (HybridCost.replySlack ar.1 ar.2 (hd o.key).2).2
        (HybridCost.replySlack ar.1 ar.2 (hz o.key)).2
        (HybridCost.replySlack ar.1 ar.2 (auxiliarySmall c w o.key)).2
    have tail := ih link.2.2 (fun _ h => sub (List.mem_cons_of_mem _ h)) (by
      rintro (_|i)
      · exact growth.main
      · exact wire i) ans.tail
    have main : output (z o.key) (rows c w o.key) ≡ product (factors o y)
        [ZMOD (c.pub.p:ℤ)] := by
      rw [link.1]
      exact mainEq c w gap o.key _ hx hy
    have aux : auxOutput (auxiliary c w o.key) (rows c w o.key) ≡
        (rows c w o.key).a * (rows c w o.key).b [ZMOD (c.pub.p:ℤ)] := by
      rw [auxiliaryAt c w mem]
      exact auxEq c w gap _
    have fg := Checks.honestSacrifice (p := c.pub.p)
      (g := gate z (auxiliary c w) (rows c w) y o) (Nat.ofBits w.1) (by
        have e := (ZMod.intCast_eq_intCast_iff _ _ c.pub.p).mpr main
        rw [product,Int.cast_mul] at e
        exact e) (by
        have e := (ZMod.intCast_eq_intCast_iff _ _ c.pub.p).mpr aux
        rw [Int.cast_mul] at e
        exact e)
    rw [load_cons,Circuit.correct,pending,Adapter.differences]
    change _ ∧ passed _ _ ∧ passed _ (verification _ _ _ _ _ _ ::
      residuals de (Nat.ofBits w.1) z (auxiliary c w) (rows c w) os)
    simp only [passed,List.forall_mem_cons]
    refine ⟨⟨main,tail.1⟩,⟨?_,?_,tail.2.1⟩,?_,tail.2.2⟩
    · rw [link.2.1,deAt,Prod.fst,reduceEq c growth.left]
      exact fg.1
    · rw [link.2.1,deAt,Prod.snd,reduceEq c growth.right]
      exact fg.2.1
    · simp only [link.2.1,deAt,reduceEq c growth.left,reduceEq c growth.right]
      unfold verification check
      push_cast
      have fh := fg.2.2
      push_cast at fh
      exact fh

/-! ## Honest service calls -/

theorem holders : (snapshot (∅ : Roster d)).honest = range d.n := by
  simp [snapshot,Concrete.roster]

theorem gap : Adapter.Gap c (snapshot ∅) := by
  unfold Adapter.Gap
  rw [holders]
  exact c.params.gap

theorem zero {xs : List ℤ} (size : Adapter.fits d xs) (ok : passed c.pub.p xs) :
    eligible (zeroChecks c ∅ xs) = true := by
  apply List.all_eq_true.mpr
  intro offer h
  obtain ⟨k,_,rfl⟩ := List.mem_map.mp h
  suffices (HybridCalls.zero (snapshot ∅) c.pub.q c.pub.p
      (Adapter.packet (d.n-t) (fun _ => xs) k)).answer false = true by
    simpa only [Adapter.test,Offer.answer,Bool.not_false,Bool.and_true] using this
  apply HybridCalls.zeroPass.mpr
  refine ⟨?_,rfl⟩
  intro j
  let i := k*(d.n-t)+j.val
  have val : |Adapter.readAt xs i| ≤ (d.R:ℤ)*level d^31 ∧
      (Adapter.readAt xs i : ZMod c.pub.p) = 0 := by
    unfold Adapter.readAt
    by_cases hi : i < xs.length
    · rw [List.getElem?_eq_getElem hi,Option.getD_some]
      exact ⟨size _ (List.getElem_mem _),ok _ (List.getElem_mem _)⟩
    · rw [List.getElem?_eq_none (by omega),Option.getD_none,abs_zero,Int.cast_zero]
      exact ⟨mul_nonneg c.params.r0 (pow_nonneg c.params.l0 _),rfl⟩
  rw [holders,Checks.decodeUnique c.pub.valid (Adapter.packet (d.n-t) (fun _ => xs) k j)
    (Parameters.centeredSmall c.params.r0 c.params.l c.params.gap val.1 (by decide))
    (fun _ _ => rfl)]
  exact val.2

theorem noBad : (snapshot (∅ : Roster d)).corrupt = ∅ := by
  rw [locked]
  simp [Concrete.roster]

theorem maskEligible (p : Payload γ) (v : View γ d s) (j : γ) (i : Fin d.n) (k : Fin 4) :
    (Adapter.maskOffer c (pack c ∅ ∅ v p) j i.val k v).eligible = true := by
  simp [Adapter.maskOffer,Adapter.offer,pack,noBad]

theorem inputEligible (p : Payload γ) (v : View γ d s) :
    eligible ((List.range d.inputs).map fun i => Adapter.inputOffer c (pack c ∅ ∅ v p) i v)
      = true := by
  simp [eligible,Adapter.inputOffer,Adapter.offer,pack,noBad]

theorem cleanDeal (p : Payload γ) (v : View γ d s) :
    Adapter.deal c (pack c ∅ ∅ v p) = blankDeal γ := by
  simp [Adapter.deal,blankDeal,pack,noBad]

theorem initialReplacement (p : Payload γ) (v : View γ d s) (x : Circuit.Wires)
    (h : Clock γ d t) :
    Adapter.replacement c (pack c ∅ ∅ v p) (c.read x univ w ∅ h) = fun _ => 0 := by
  funext i
  simp [Adapter.replacement,pack,noBad,Spec.read,Spec.disclosedAt]

/-! ## Reply channels and integer readback -/

variable (king : Fin d.n) (p : Payload γ)

def answers (xs : List ℤ) := returnRows c king ∅ (gather (d:=d) xs ∅ p) p

theorem kingAnswer (xs : List ℤ) (j : ℕ) :
    answers c king p xs j = fun _ => reduce c (Adapter.readAt xs j) := by
  funext i
  rw [answers,returnRows,ite_eq_right (notMem_empty _)]
  unfold reduce Adapter.reduce
  apply congrArg
  apply HybridCalls.decodeEq c.pub.valid
  intro a ha
  simp only [gather,Adapter.gathered,holders,ite_eq_left ha]

theorem eligibleKing (xs : List ℤ) :
    eligible (kingCheck c ∅ king (answers c king p xs) xs.length) = true := by
  apply List.all_eq_true.mpr
  intro v mem
  obtain ⟨j,_,rfl⟩ := List.mem_map.mp mem
  rw [kingAnswer]
  have h := HybridCost.replyComplete (f := snapshot (∅ : Roster d))
    (c.pub.valid.mono (snapshot ∅).subset) c.params.r (Adapter.arithmetic c).1 (gap c)
    (show (0:ℤ) < c.pub.p by exact_mod_cast c.pub.pos)
    (show (c.pub.p:ℤ) % 2 = 1 by exact_mod_cast c.pub.odd) (Adapter.arithmetic c).2
    king.val (Checks.decode c.pub.q (range d.n) (fun _ => Adapter.readAt xs j))
    (msg := fun _ => reduce c (Adapter.readAt xs j)) (fun _ _ => rfl)
  simpa only [Offer.answer,Bool.not_false,Bool.and_true] using h

theorem replyRead (xs : List ℤ) (os : Code (K γ d t)) (k : K γ d t) (off : ℕ) :
    Adapter.readReply c (replies ∅ king (answers c king p xs) os off k) =
      reduce c (Adapter.readAt xs (off+(ids os).idxOf k)) := by
  let v := Adapter.readAt xs (off+(ids os).idxOf k)
  have sm := Parameters.unitScale c.params.r (HybridCost.replySlack
    (Adapter.arithmetic c).1 (Adapter.arithmetic c).2 (small c v)).2
  simp only [Adapter.readReply,replies,holders,kingAnswer]
  exact Checks.decodeUnique c.pub.valid _ (Parameters.centeredSmall c.params.r0
    c.params.l c.params.gap sm (by decide)) (fun _ _ => rfl)

theorem readReduced {xs : List ℤ} {j : ℕ} {z : ℤ}
    (h : (xs.map (reduce c))[j]? = some z) : reduce c (Adapter.readAt xs j) = z := by
  rw [List.getElem?_map] at h
  rw [Adapter.readAt]
  cases e : xs[j]? <;> simp [e] at h ⊢
  exact h

theorem readKey (os : Code (K γ d t)) (z : Row (K γ d t)) (k : K γ d t)
    (hk : k ∈ ids os) : ((ids os).map z)[(ids os).idxOf k]? = some (z k) := by
  simp only [List.getElem?_map,List.getElem?_idxOf hk,Option.map_some]

theorem mainRead (link : Links c w z de y os) :
    (Signals.main z (rows c w) y os).map (reduce c) = (ids os).map z := by
  induction os generalizing y with
  | nil => rfl
  | cons o os ih =>
    rw [Links] at link
    rw [Signals.main,List.map_cons]
    exact congrArg₂ List.cons link.1.symm (ih link.2.2)

theorem parts (a : ℕ) (os : Code (K γ d t)) (y : Circuit.Wires) (z : Row (K γ d t)) :
    let vs := pending a z (rows c w) y os
    Adapter.splitPairs (Adapter.differences (fun _ => (0,0)) os vs) =
      (vs.map Prod.fst,vs.map Prod.snd) := by
  induction os generalizing y with
  | nil => rfl
  | cons o os ih =>
    dsimp only
    simp only [pending,Adapter.differences,Adapter.splitPairs,sub_zero,List.map_cons,ih]

theorem deRead (link : Links c w z de y os) :
    (Adapter.openings os (pending (Nat.ofBits w.1) z (rows c w) y os)).map (reduce c) =
      ((ids os).map (fun k => (de k).1)) ++ ((ids os).map (fun k => (de k).2)) := by
  rw [Adapter.openings,Adapter.concatenate,parts,List.map_append]
  suffices (List.map (reduce c) ((pending (Nat.ofBits w.1) z (rows c w) y os).map Prod.fst) =
      (ids os).map (fun k => (de k).1)) ∧
      (List.map (reduce c) ((pending (Nat.ofBits w.1) z (rows c w) y os).map Prod.snd) =
      (ids os).map (fun k => (de k).2)) from congrArg₂ List.append this.1 this.2
  induction os generalizing y with
  | nil => exact ⟨rfl,rfl⟩
  | cons o os ih =>
    rw [Links] at link
    have tail := ih link.2.2
    rw [pending,List.map_cons,List.map_cons,List.map_cons,List.map_cons]
    exact ⟨congrArg₂ List.cons (congrArg Prod.fst link.2.1.symm) tail.1,
      congrArg₂ List.cons (congrArg Prod.snd link.2.1.symm) tail.2⟩

theorem auxRead :
    Adapter.row c (replies ∅ king (answers c king p (aux (rows c w) c.code)) c.code)
      c.code = auxiliary c w := by
  funext k
  change (if k ∈ ids c.code then _ else (0:ℤ)) = _
  unfold auxiliary
  split
  · rename_i hk
    rw [replyRead,zero_add]
    apply readReduced
    simpa only [ids,aux,auxAt,List.map_map,Function.comp_def] using
      readKey c.code (auxAt c w) k hk
  · rfl

theorem pairRead (link : Links c w z de y c.code)
    (unused : ∀ k ∉ ids c.code, de k = (0,0)) :
    let xs := Adapter.openings c.code (pending (Nat.ofBits w.1) z (rows c w) y c.code)
    let ms := answers c king p xs
    Adapter.pair c (replies ∅ king ms c.code) (replies ∅ king ms c.code c.code.length) = de := by
  intro xs ms
  funext k
  by_cases hk : k ∈ ids c.code
  · have len : ((ids c.code).map (fun i => (de i).1)).length = c.code.length :=
      by simp [ids]
    have hi := List.idxOf_lt_length_iff.mpr hk
    simp only [Adapter.pair,Adapter.row,show k ∈ c.code.map Instruction.key from hk,
      ite_true,ms,replyRead,zero_add]
    apply Prod.ext
    · apply readReduced
      rw [show xs.map (reduce c) = _ from deRead c w link,
        List.getElem?_append_left (by simpa only [List.length_map] using hi)]
      exact readKey c.code (fun i => (de i).1) k hk
    · apply readReduced
      rw [show xs.map (reduce c) = _ from deRead c w link,
        List.getElem?_append_right (by rw [len]; omega),len,Nat.add_sub_cancel_left]
      exact readKey c.code (fun i => (de i).2) k hk
  · simp only [Adapter.pair,Adapter.row,ite_eq_right (show k ∉ c.code.map Instruction.key from hk)]
    exact (unused k hk).symm

/-! ## Incremental installation of whole layers -/

def restrictRow (z : Row (K γ d t)) (i : ℕ) : Row (K γ d t) :=
  fun k => if k ∈ ids (c.code.take i) then z k else 0

theorem restrictAt (z : Row (K γ d t)) (i : ℕ) :
    ∀ o ∈ c.code.take i, restrictRow c z i o.key = z o.key :=
  fun o h => ite_eq_left (List.mem_map.mpr ⟨o,h,rfl⟩)

theorem restrictSmall (hz : c.Small z) (i : ℕ) : c.Small (restrictRow c z i) := by
  intro k
  rw [restrictRow]
  split
  · exact hz _
  · exact c.zero k

theorem restrictStart (z : Row (K γ d t)) : restrictRow c z 0 = fun _ => 0 := by
  funext k
  simp [restrictRow,ids]

theorem restrictEnd (unused : ∀ k ∉ ids c.code, z k = 0) :
    restrictRow c z c.code.length = z := by
  funext k
  rw [restrictRow,List.take_length]
  split
  · rfl
  · exact (unused k (by assumption)).symm

def layerList (z : Row (K γ d t)) (y : Circuit.Wires) (i : ℕ) :=
  ((Signals.main (restrictRow c z i) (rows c w) y c.code).take (available c.code i)).drop i

def layerCode (i : ℕ) := (c.code.take (available c.code i)).drop i

theorem layerRead (link : Links c w z de y c.code)
    {i : ℕ} (hi : i < c.code.length) :
    let ms := answers c king p (layerList c w z y i)
    joinRows c (restrictRow c z i) (layerCode c i)
      (replies ∅ king ms (layerCode c i)) = restrictRow c z (available c.code i) := by
  intro ms
  have le := (lt_available c.code hi).le
  have parts : ids (c.code.take (available c.code i)) =
      ids (c.code.take i) ++ ids (layerCode c i) := by
    simp only [ids,layerCode,← List.map_append]
    rw [show c.code.take i ++ (c.code.take (available c.code i)).drop i =
      c.code.take (available c.code i) from by
      simpa only [List.take_take,min_eq_left le] using
        List.take_append_drop i (c.code.take (available c.code i))]
  have xs : (layerList c w z y i).map (reduce c) = (ids (layerCode c i)).map z := by
    rw [layerList,availableProducts _ z _ _ (restrictAt c z i),
      List.map_drop,List.map_take,mainRead c w link]
    simp only [ids,layerCode,List.map_drop,List.map_take]
  funext k
  simp only [joinRows,restrictRow,parts,List.mem_append]
  by_cases hk : k ∈ ids (layerCode c i)
  · simp only [hk,or_true,ite_true]
    dsimp only [ms]
    rw [replyRead,zero_add]
    apply readReduced
    rw [xs]
    exact readKey (layerCode c i) z k hk
  · simp [hk]

/-! ## A complete arithmetic transcript for every tape -/

variable (x : Circuit.Wires)

def batch (z : Row (K γ d t)) : Batch γ d t :=
  ⟨blankDeal _,∅,fun _ => 0,z,auxiliary c w⟩

def input := c.inputs x univ (beginning (blankDeal _)) (deck w)

def answer := clear c.pub.p (c.normalize x) c.code

def published := Adapter.published c.code (answer c x)

theorem noReplacements (z : Row (K γ d t)) :
    c.ideal x (batch c w z) = answer c x := by
  have eq : Ideal.effective (c.deadline (batch c w z)) (c.normalize x) = c.normalize x := by
    funext i
    simp [Spec.deadline,Ideal.effective,batch]
  rw [Spec.ideal,eq,answer]

def prelimRows (z : Row (K γ d t)) (de : Diff (K γ d t)) :=
  Adapter.concatenate (Adapter.differences de c.code
    (pending (Nat.ofBits w.1) z (rows c w) (input c w x) c.code))

def residualRows (z : Row (K γ d t)) (de : Diff (K γ d t)) :=
  residuals de (Nat.ofBits w.1) z (auxiliary c w) (rows c w) c.code

def sent (z : Row (K γ d t)) :=
  Adapter.published c.code (c.released x (batch c w z) (deck w) univ)

structure Transcript (z : Row (K γ d t)) (de : Diff (K γ d t)) : Prop where
  valid : c.Valid ∅ (batch c w z)
  links : Links c w z de (input c w x) c.code
  unused : ∀ k ∉ ids c.code, z k = 0 ∧ de k = (0,0)
  verified : c.Tested x univ w (.released (batch c w z) de none)
  correct : c.Sound x univ w (.released (batch c w z) de none)
  prelim : eligible (zeroChecks c ∅ (prelimRows c w x z de)) = true
  residual : eligible (zeroChecks c ∅ (residualRows c w z de)) = true
  votes : ∀ p q, eligible (voteChecks c ∅ ∅ (flag c ∅ (sent c w x z) p) q) = true
  result : c.output x (batch c w z) (deck w) univ = answer c x
  delivery : ∀ p i, (reconstructed c (sent c w x z).length
    (receive c ∅ (sent c w x z) p i)).map (· % (c.pub.p:ℤ)) = published c x

theorem complete (wide : Full c) : ∃ z de, Transcript c w x z de := by
  obtain ⟨z,de,hz,hd,link,unused⟩ := build c w c.unique (input c w x)
  let b := batch c w z
  have valid : c.Valid ∅ b :=
    ⟨clean,Subset.rfl,by intro i hi; contradiction,hz,auxiliarySmall c w⟩
  have small : ∀ i, |input c w x i| ≤ (d.R:ℤ)*level d^16 :=
    Adapter.boundedInputs c b valid.inputs x univ w
  have eq := honest c w wide hz hd link (List.Subset.refl _) small (c.ideal x b)
  have correct : c.Sound x univ w (.released b de none) := by
    rintro _ _ _ e
    cases e
    exact eq.1
  have size := Adapter.testSizes c c.literals small (Adapter.boundedMasks c clean w)
    hz (auxiliarySmall c w) hd (Nat.ofBits_lt_two_pow w.1)
  have votes (p q : Payload γ) :
      eligible (voteChecks c ∅ ∅ (flag c ∅ (sent c w x z) p) q) = true :=
    honestComplete c (publishedSize c valid w x (.inr rfl)) p q _
  have out := (releaseMod c (T := univ) (b := b) w x
    (a := Nat.ofBits w.1) (de := de) eq.1).2
  refine ⟨z,de,valid,link,unused,⟨⟨hd,Adapter.authenticate eq.2.1⟩,eq.2.2⟩,
    correct,?_,zero c size.2 eq.2.2,votes,out.trans (noReplacements c w x z),?_⟩
  · apply zero c
    · exact fun v h => size.1 v ((Adapter.memConcat _ _).mp h)
    · exact fun v h => eq.2.1 v ((Adapter.memConcat _ _).mp h)
  · intro p i
    have same := (commonSignal c w x valid (Or.inr rfl) Subset.rfl Subset.rfl
      (gap c) correct (votes p p)).2 i (notMem_empty _)
    rw [show c.ideal x b = answer c x from noReplacements c w x z] at same
    exact same

theorem designComplete {lam} [Fintype γ] (a : Design γ lam)
    (ω : Coins γ a.sizes a.s) (x : Circuit.Wires) :
    ∃ z de, Transcript a.protocol ω x z de :=
  complete a.protocol ω x (full a)

end CRTActive.Hybrid.Wire.Honest
