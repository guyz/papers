module
public import Core
public import Mathlib.Data.Nat.ChineseRemainder
public import Mathlib.Data.ZMod.ValMinAbs
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Data.Fintype.Prod
public import Mathlib.RingTheory.Coprime.Lemmas
public import Mathlib.Tactic.FieldSimp

/-!
# Reconstruction, binding and range tests

A coordinate is represented by any integer in its residue class.
The honest set used by an analysis can be any subset of the senders.
-/

@[expose] public section
noncomputable section
open Finset Function
namespace CRTActive.Checks

section Counting
variable {Ω I S : Type*} [DecidableEq I] [DecidableEq S]

/-- Count bad tapes separately for each value of the information fixed
before the challenge. The multiplicity bound allows unused random bits. -/
theorem fiberCount (allTapes bad : Finset Ω) (side : Ω → I) (seed : Ω → S)
    (values : Finset S) (s : ℕ) (sub : bad ⊆ allTapes) (valid : ∀ x ∈ bad, seed x ∈ values)
    (pos : 0 < values.card)
    (balanced : ∀ i c, c ∈ values → values.card *
      (allTapes.filter (fun x => side x = i ∧ seed x = c)).card ≤
      (allTapes.filter (fun x => side x = i)).card)
    (thin : ∀ i, 2^s * ((bad.filter (fun x => side x = i)).image seed).card ≤ values.card) :
    2^s * bad.card ≤ allTapes.card := by
  let sides := allTapes.image side
  have hb : Set.MapsTo side bad sides := fun _ hx => mem_image_of_mem side (sub hx)
  have ha : Set.MapsTo side allTapes sides := fun _ hx => mem_image_of_mem side hx
  rw [card_eq_sum_card_fiberwise hb, card_eq_sum_card_fiberwise ha, mul_sum]
  apply sum_le_sum
  intro i _
  let b := bad.filter fun x => side x = i
  let a := allTapes.filter fun x => side x = i
  have hc : Set.MapsTo seed b (b.image seed) := fun _ hx => mem_image_of_mem seed hx
  have hi : values.card * b.card ≤ (b.image seed).card * a.card := by
    rw [card_eq_sum_card_fiberwise hc, mul_sum, ← smul_eq_mul, ← sum_const]
    apply sum_le_sum
    intro c hm
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hm
    refine le_trans (Nat.mul_le_mul_left _ (card_le_card ?_))
      (balanced i (seed x) (valid x (mem_filter.mp hx).1))
    intro y hy
    obtain ⟨hy',eq⟩ := mem_filter.mp hy
    obtain ⟨yb,sy⟩ := mem_filter.mp hy'
    exact mem_filter.mpr ⟨sub yb,sy,eq⟩
  apply Nat.le_of_mul_le_mul_left _ pos
  calc
    values.card * (2^s * b.card) = 2^s * (values.card * b.card) := by ring
    _ ≤ 2^s * ((b.image seed).card * a.card) := Nat.mul_le_mul_left _ hi
    _ ≤ values.card * a.card := by
      rw [← mul_assoc]
      exact Nat.mul_le_mul_right _ (thin i)

/-- The challenge is an explicit independent uniform factor of the tape space. -/
theorem equivCount [Fintype Ω] [Fintype I] [Fintype S] (split : Ω ≃ I × S)
    (bad : Finset Ω) (s : ℕ)
    (thin : ∀ i, 2^s * ((bad.filter (fun x => (split x).1 = i)).image
      (fun x => (split x).2)).card ≤ Fintype.card S) :
    2^s * bad.card ≤ Fintype.card Ω := by
  have hm : Set.MapsTo (fun x => (split x).1) bad (univ : Finset I) :=
    fun _ _ => mem_univ _
  rw [Fintype.card_congr split, Fintype.card_prod, card_eq_sum_card_fiberwise hm,
    mul_sum, ← card_univ, ← smul_eq_mul, ← sum_const]
  apply sum_le_sum
  intro i _
  have h := thin i
  rw [card_image_of_injOn] at h
  · exact h
  · intro x hx y hy eq
    exact split.injective (Prod.ext ((mem_filter.mp hx).2.trans (mem_filter.mp hy).2.symm) eq)

end Counting


variable {q : ℕ → ℕ} {A H K : Finset ℕ} {n s p : ℕ} {x y z B U : ℤ}

def Valid (q : ℕ → ℕ) (A : Finset ℕ) : Prop :=
  (∀ i ∈ A, q i ≠ 0) ∧ (A : Set ℕ).Pairwise (Nat.Coprime on q)

theorem Valid.mono (h : Valid q A) (sub : H ⊆ A) : Valid q H :=
  ⟨fun i hi => h.1 i (sub hi), h.2.mono sub⟩

def modulus (q : ℕ → ℕ) (A : Finset ℕ) : ℕ := ∏ i ∈ A, q i

theorem Valid.nezero (h : Valid q A) : NeZero (modulus q A) :=
  ⟨prod_ne_zero_iff.mpr h.1⟩

open scoped Classical in
def raw (q : ℕ → ℕ) (A : Finset ℕ) (msg : ℕ → ℤ) : ℕ :=
  if h : Valid q A then
    (Nat.chineseRemainderOfFinset (fun i => (msg i % (q i : ℤ)).toNat) q A h.1 h.2).1
  else 0

def decode (q : ℕ → ℕ) (A : Finset ℕ) (msg : ℕ → ℤ) : ℤ :=
  (raw q A msg : ZMod (modulus q A)).valMinAbs

theorem decodeAt (h : Valid q A) (msg : ℕ → ℤ) {i : ℕ} (hi : i ∈ A) :
    (decode q A msg : ZMod (q i)) = (msg i : ZMod (q i)) := by
  have eq : (decode q A msg : ZMod (modulus q A)) =
      ((raw q A msg : ℤ) : ZMod (modulus q A)) := by
    simp only [decode, ZMod.coe_valMinAbs, Int.cast_natCast]
  rw [ZMod.intCast_eq_intCast_iff, Int.modEq_iff_dvd] at eq
  rw [ZMod.intCast_eq_intCast_iff]
  refine Int.ModEq.trans (b := (raw q A msg : ℤ)) ?_ ?_
  · apply Int.modEq_iff_dvd.mpr
    refine dvd_trans ?_ eq
    exact_mod_cast (dvd_prod_of_mem q hi)
  · have hc := Int.natCast_modEq_iff.mpr
      ((Nat.chineseRemainderOfFinset (fun j => (msg j % (q j : ℤ)).toNat)
        q A h.1 h.2).2 i hi)
    rw [Int.toNat_of_nonneg (Int.emod_nonneg _ (by exact_mod_cast h.1 i hi))] at hc
    rw [raw, dite_eq_left h]
    unfold Int.ModEq at hc ⊢
    rwa [Int.emod_emod] at hc

theorem liftDvd (h : Valid q H)
    (eq : ∀ i ∈ H, (x : ZMod (q i)) = (y : ZMod (q i))) :
    (modulus q H : ℤ) ∣ y - x := by
  rw [modulus, Nat.cast_prod]
  apply prod_dvd_of_coprime
  · intro i hi j hj hij
    exact (h.2 hi hj hij).isCoprime
  · intro i hi
    exact Int.modEq_iff_dvd.mp ((ZMod.intCast_eq_intCast_iff _ _ _).mp (eq i hi))

theorem decodeMinimal (h : Valid q A) (msg : ℕ → ℤ)
    (hy : (modulus q A : ℤ) ∣ y - decode q A msg) :
    |decode q A msg| ≤ |y| := by
  have := h.nezero
  have hc : - (modulus q A : ℤ) < decode q A msg * 2 ∧
      decode q A msg * 2 ≤ (modulus q A : ℤ) :=
    ZMod.valMinAbs_mem_Ioc _
  by_contra! hy'
  have ne : y ≠ decode q A msg := fun he => by rw [he] at hy'; exact lt_irrefl _ hy'
  have le := Int.le_of_dvd (abs_pos.mpr (sub_ne_zero.mpr ne)) ((dvd_abs _ _).mpr hy)
  have tri := abs_sub y (decode q A msg)
  rcases le_total 0 (decode q A msg) with hg | hg
  · rw [abs_of_nonneg hg] at hy' tri
    omega
  · rw [abs_of_nonpos hg] at hy' tri
    omega

theorem smallEq (h : Valid q H) (hx : 2 * |x| < (modulus q H : ℤ))
    (hy : 2 * |y| < (modulus q H : ℤ))
    (eq : ∀ i ∈ H, (x : ZMod (q i)) = (y : ZMod (q i))) : x = y := by
  by_contra ne
  have le := Int.le_of_dvd (abs_pos.mpr (sub_ne_zero.mpr (Ne.symm ne)))
    ((dvd_abs _ _).mpr (liftDvd h eq))
  have tri := abs_sub y x
  omega

theorem decodeUnique (h : Valid q H) (msg : ℕ → ℤ)
    (hx : 2 * |x| < (modulus q H : ℤ))
    (eq : ∀ i ∈ H, (msg i : ZMod (q i)) = (x : ZMod (q i))) :
    decode q H msg = x := by
  have matchAt (i : ℕ) (hi : i ∈ H) := (decodeAt h msg hi).trans (eq i hi)
  have le := decodeMinimal h msg (liftDvd h matchAt)
  exact smallEq h (by omega) hx matchAt

/-- An accepted lift on an honest set remains fixed when the set shrinks. -/
theorem shrink (h : Valid q H) (hk : K ⊆ H) (msg : ℕ → ℤ)
    (bound : 2 * |decode q H msg| < (modulus q K : ℤ)) :
    decode q K msg = decode q H msg :=
  decodeUnique (h.mono hk) msg bound fun _ hi => (decodeAt h msg (hk hi)).symm

/-- After a change of input the new lift is the old lift plus its prescribed
translation. This also applies if additional recipients have been corrupted. -/
theorem translatedShrink (h : Valid q H) (hk : K ⊆ H) (old new : ℕ → ℤ) (δ : ℤ)
    (bound : 2 * |decode q H old + δ| < (modulus q K : ℤ))
    (shift : ∀ i ∈ K, (new i : ZMod (q i)) = (old i : ZMod (q i)) + (δ : ZMod (q i))) :
    decode q K new = decode q H old + δ := by
  apply decodeUnique (h.mono hk) new bound
  intro i hi
  rw [shift i hi, Int.cast_add, decodeAt h old (hk hi)]

/-- The receiver uses all messages, including arbitrary dishonest ones. -/
theorem openedUnique (h : Valid q A) (hh : H ⊆ A) (msg : ℕ → ℤ)
    (gap : 2 * U < (modulus q H : ℤ)) (accept : |decode q A msg| ≤ U)
    (small : |x| ≤ U) (honest : ∀ i ∈ H, (msg i : ZMod (q i)) = (x : ZMod (q i))) :
    decode q A msg = x :=
  smallEq (h.mono hh) (by omega) (by omega)
    fun i hi => (decodeAt h msg (hh hi)).trans (honest i hi)

/-- A successful release binds the field answer to the programmed integer. -/
theorem outputUnique (h : Valid q (range n)) (hh : H ⊆ range n) (msg : ℕ → ℤ)
    (gap : 2 * U < (modulus q H : ℤ)) (accept : |decode q (range n) msg| ≤ U)
    (small : |x + y| ≤ U)
    (honest : ∀ i ∈ H, (msg i : ZMod (q i)) = (x : ZMod (q i)) + (y : ZMod (q i)))
    (answer : ZMod p) (program : (y : ZMod p) = answer - (x : ZMod p)) :
    (decode q (range n) msg : ZMod p) = answer := by
  rw [openedUnique h hh msg gap accept small (fun i hi => by
    rw [honest i hi, Int.cast_add]), Int.cast_add, program]
  ring


/-- The receiver for row i has index i mod n. -/
def rows (n s : ℕ) (H : Finset ℕ) : Finset ℕ :=
  (range (4*s)).filter fun i => i % n ∈ H

theorem rowsEnough (hn : 0 < n) (hs : n ≤ s) (hh : H ⊆ range n)
    (majority : n ≤ 2 * H.card) : s ≤ (rows n s H).card := by
  let d := 4*s/n
  have rem := Nat.mod_lt (4*s) hn
  have split : n*d + 4*s%n = 4*s := Nat.div_add_mod _ _
  have low := Nat.mul_le_mul_right d majority
  rw [mul_assoc] at low
  have enough : s ≤ H.card * d := by omega
  have one (i : ℕ) (hi : i ∈ H) :
      d ≤ ((range (4*s)).filter (fun r => r%n = i)).card := by
    have ilt := mem_range.mp (hh hi)
    rw [← card_range d]
    apply card_le_card_of_injOn (fun k => i + n*k)
    · intro k hk
      have lt : n * (k+1) ≤ n*d := Nat.mul_le_mul_left _ (mem_range.mp hk)
      rw [Nat.mul_succ] at lt
      exact mem_filter.mpr ⟨mem_range.mpr (by change i + n*k < 4*s; omega),
        (Nat.add_mul_mod_self_left i n k).trans (Nat.mod_eq_of_lt ilt)⟩
    · intro k _ j _ eq
      exact Nat.mul_left_cancel hn (Nat.add_left_cancel eq)
  rw [rows, ← sum_card_fiberwise_eq_card_filter]
  exact enough.trans (by simpa using sum_le_sum one)

abbrev Block := ℕ → ℕ → ℤ

def lifts (q : ℕ → ℕ) (H : Finset ℕ) (X : Block) (j : ℕ) : ℤ :=
  decode q H (X j)

/-- For each honest receiver the adversary may provide a different vector.
The honest entries are computed locally, modulo each holder's own modulus. -/
def WindowAccept (q : ℕ → ℕ) (n s : ℕ) (H : Finset ℕ) (X Z : Block)
    (U : ℤ) (c : Finset ℕ) : Prop :=
  ∀ r ∈ rows n s H, ∃ msg : ℕ → ℤ,
    (∀ i ∈ H, (msg i : ZMod (q i)) =
      ((Z r i + ∑ j ∈ range s, term (fun k => X k i) s r c j : ℤ) : ZMod (q i))) ∧
    |decode q (range n) msg| ≤ U

theorem windowPasses (h : Valid q (range n)) (hh : H ⊆ range n)
    {X Z : Block} {c : Finset ℕ} (ha : WindowAccept q n s H X Z U c)
    (r : ℕ) (hr : r ∈ rows n s H) :
    passes (lifts q H X) s r (lifts q H Z r) (modulus q H) U c := by
  obtain ⟨msg, honest, bound⟩ := ha r hr
  refine ⟨_,bound,liftDvd (h.mono hh) ?_⟩
  intro i hi
  rw [decodeAt h msg (hh hi), honest i hi, Int.cast_add, Int.cast_add,
    lifts, decodeAt (h.mono hh) (Z r) hi, Int.cast_sum, Int.cast_sum]
  congr 1
  apply sum_congr rfl
  intro j _
  simp only [term]
  split
  · exact decodeAt (h.mono hh) (X j) hi
  · rfl

theorem rangeCount (h : Valid q (range n)) (hn : 0 < n) (hs : n ≤ s)
    (hh : H ⊆ range n) (majority : n ≤ 2 * H.card) (hu : 0 ≤ U)
    {X Z : Block} (bad : ∃ j < s, 2^s * (2*U) < |lifts q H X j|)
    (hits : Finset (Finset ℕ)) (seeds : ∀ c ∈ hits, c ⊆ range (s+4*s-1))
    (accept : ∀ c ∈ hits, WindowAccept q n s H X Z U c) :
    2^s * hits.card ≤ ((range (s+4*s-1)).powerset).card := by
  have sound := windowSoundness (lifts q H Z) (rows n s H) hits
    (show rows n s H ⊆ range (4*s) from filter_subset _ _) hu
    (fun j _ _ hy => decodeMinimal (h.mono hh) (X j) hy)
    bad seeds (fun c hc => windowPasses h hh (accept c hc))
  refine le_trans (Nat.mul_le_mul_left (2^s) sound) ?_
  rw [← pow_add, card_powerset, card_range]
  have := rowsEnough hn hs hh majority
  exact Nat.pow_le_pow_right (by decide) (by omega)


/-- A bad private block exceeds the threshold used by rangeCount. -/
theorem privateThreshold {R L : ℤ} (a : ℕ) (r : 0 ≤ R) (l : 2 ≤ L) (bits : 2^s ≤ L) :
    2^s * (2*(R * L^(a+6))) ≤ R * L^(a+8) := by
  have pl : 0 ≤ L := by omega
  calc
    _ ≤ L * (L * (R * L^(a+6))) :=
      mul_le_mul bits (mul_le_mul_of_nonneg_right l (by positivity))
        (by positivity) pl
    _ = R * L^(a+8) := by ring

theorem reductionThreshold {L : ℤ} (l : 2 ≤ L) (bits : 2^s ≤ L) :
    2^s * (2*L^2) ≤ L^4 := by
  have pl : 0 ≤ L := by omega
  calc
    _ ≤ L * (L * L^2) :=
      mul_le_mul bits (mul_le_mul_of_nonneg_right l (by positivity))
        (by positivity) pl
    _ = L^4 := by ring

/-- A seed is the set of positions at which its bit equals one. -/
def bitSet {k : ℕ} (c : Fin k → Bool) : Finset ℕ :=
  (univ.filter fun i => c i).image Fin.val

theorem bitSet_subset {k : ℕ} (c : Fin k → Bool) : bitSet c ⊆ range k := by
  intro j hj
  obtain ⟨i, _, rfl⟩ := mem_image.mp hj
  exact mem_range.mpr i.isLt

theorem bitSet_injective {k : ℕ} : Injective (bitSet (k := k)) := by
  have mem (c : Fin k → Bool) (i : Fin k) : i.val ∈ bitSet c ↔ c i = true := by
    simp [bitSet, Fin.val_inj]
  intro a b h
  funext i
  have eq : a i = true ↔ b i = true := by rw [← mem, ← mem, h]
  exact Bool.eq_iff_iff.mpr eq

theorem ofBits_injective {k : ℕ} : Injective (@Nat.ofBits k) := by
  intro a b h
  funext i
  have eq := congrArg (fun t : ℕ => t.testBit i.val) h
  simpa [Nat.testBit_ofBits, i.isLt] using eq

variable {Ω I : Type*} [Fintype Ω] [Fintype I] [DecidableEq I]

/-- The challenge can be reused across blocks. For each nonempty fiber,
choose one fixed bad block. All accepted tapes must pass that block. -/
theorem rangeTrial (h : Valid q (range n)) (hn : 0 < n) (hs : n ≤ s)
    (hh : H ⊆ range n) (majority : n ≤ 2 * H.card) (hu : 0 ≤ U)
    (split : Ω ≃ I × (Fin (s+4*s-1) → Bool)) (bad : Finset Ω)
    (fixed : ∀ w ∈ bad, ∃ X Z : Block, (∃ j < s, 2^s * (2*U) < |lifts q H X j|) ∧
      ∀ v ∈ bad, (split v).1 = (split w).1 →
        WindowAccept q n s H X Z U (bitSet (split v).2)) :
    2^s * bad.card ≤ Fintype.card Ω := by
  apply equivCount split
  intro i
  let b := bad.filter fun w => (split w).1 = i
  let seeds := b.image fun w => (split w).2
  by_cases empty : b = ∅
  · change 2^s * (b.image _).card ≤ _
    simp [empty]
  obtain ⟨w,hw⟩ := nonempty_iff_ne_empty.mpr empty
  obtain ⟨wb,wi⟩ := mem_filter.mp hw
  obtain ⟨X,Z,hx,acc⟩ := fixed w wb
  have sound := rangeCount h hn hs hh majority hu (Z := Z) hx (seeds.image bitSet)
    (by
      intro c hc
      obtain ⟨d,_,rfl⟩ := mem_image.mp hc
      exact bitSet_subset d)
    (by
      intro c hc
      obtain ⟨d,hd,rfl⟩ := mem_image.mp hc
      obtain ⟨v,hv,rfl⟩ := mem_image.mp hd
      obtain ⟨vb,vi⟩ := mem_filter.mp hv
      exact acc v vb (vi.trans wi.symm))
  rw [card_image_of_injective _ bitSet_injective, card_powerset, card_range] at sound
  rw [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
  exact sound

end CRTActive.Checks
