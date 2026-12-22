module

public import Adaptive.Distribution
public import Adaptive.Budget
public import Mathlib.Data.Fintype.Sum

/-!
# A finite index for all translated random draws

Only coordinates through n dealers and I input slots are stored. The
integer representation of a circuit branch extends those coordinates
by zero, so the proof checks that a translation preserves that extension.
-/
@[expose] public section
namespace CRTActive.Slots
open Finset Masks Gates Distribution
noncomputable section

abbrev Slot (γ δ : Type) (n I : ℕ) :=
  (γ × Fin n × Fin 6) ⊕ ((δ × Fin n) ⊕ Fin I)

variable {γ δ : Type} {n I : ℕ}

/-- The second and last coordinates of a raw dealer tape are quotients. -/
def point (t : Tape) : Fin 6 → ℤ
  | 0 => t.u
  | 1 => t.v
  | 2 => t.a
  | 3 => t.b
  | 4 => t.uAux
  | _ => t.vAux

def pack (n I : ℕ) (t : Coins γ δ ℕ) : Slot γ δ n I → ℤ
  | .inl (j,i,k) => point (rawCoins (t.gate j) i.val) k
  | .inr (.inl (j,i)) => t.pad j i.val
  | .inr (.inr i) => t.input i.val

def extend (f : Fin n → ℤ) (i : ℕ) : ℤ :=
  if h : i < n then f ⟨i,h⟩ else 0

def unpack (w : Slot γ δ n I → ℤ) : Coins γ δ ℕ where
  gate j :=
    let z := fun k => extend (fun i => w (.inl (j,i,k)))
    ⟨(z 0, z 1), (z 4,z 5), z 2,z 3⟩
  pad j := extend (fun i => w (.inr (.inl (j,i))))
  input := extend (fun i => w (.inr (.inr i)))

theorem pack_unpack (w : Slot γ δ n I → ℤ) : pack n I (unpack w) = w := by
  funext k
  rcases k with ⟨j,i,k⟩ | (⟨j,i⟩ | i)
  · fin_cases k <;> simp [pack,unpack,rawCoins,point,extend]
  · simp [pack,unpack,extend]
  · simp [pack,unpack,extend]

structure Padded (n I : ℕ) (t : Coins γ δ ℕ) : Prop where
  gates : ∀ j i, n ≤ i → rawCoins (t.gate j) i = ⟨0,0,0,0,0,0⟩
  pads : ∀ j i, n ≤ i → t.pad j i = 0
  inputs : ∀ i, I ≤ i → t.input i = 0

theorem padded (w : Slot γ δ n I → ℤ) : Padded n I (unpack w) := by
  constructor
  · intro j i hi
    simp [rawCoins,unpack,extend,not_lt.mpr hi]
  · intro j i hi
    simp [unpack,extend,not_lt.mpr hi]
  · intro i hi
    simp [unpack,extend,not_lt.mpr hi]

theorem dealersExt {x y : Dealers} (h : ∀ i, rawCoins x i = rawCoins y i) : x = y := by
  apply Dealers.ext
  · exact Prod.ext (funext fun i => congrArg Tape.u (h i))
      (funext fun i => congrArg Tape.v (h i))
  · exact Prod.ext (funext fun i => congrArg Tape.uAux (h i))
      (funext fun i => congrArg Tape.vAux (h i))
  · exact funext fun i => congrArg Tape.a (h i)
  · exact funext fun i => congrArg Tape.b (h i)

theorem unpack_pack {t : Coins γ δ ℕ} (h : Padded n I t) : unpack (pack n I t) = t := by
  apply Coins.ext
  · funext j
    apply dealersExt
    intro i
    by_cases hi : i < n
    · simp [unpack,extend,hi,pack,point,rawCoins]
    · exact ((padded (pack n I t)).gates j i (not_lt.mp hi)).trans
        (h.gates j i (not_lt.mp hi)).symm
  · funext j i
    by_cases hi : i < n
    · simp [unpack,extend,hi,pack]
    · exact ((padded (pack n I t)).pads j i (not_lt.mp hi)).trans
        (h.pads j i (not_lt.mp hi)).symm
  · funext i
    by_cases hi : i < I
    · simp [unpack,extend,hi,pack]
    · exact ((padded (pack n I t)).inputs i (not_lt.mp hi)).trans
        (h.inputs i (not_lt.mp hi)).symm

variable {cfg : Config γ δ ℕ} {old new : Data δ ℕ}

theorem padded_move (geom : Geometry cfg) (cover : cfg.m+1 ≤ n)
    (fixed : ∀ i, I ≤ i → new.input i = old.input i) (r : γ → ℕ → Tape)
    {t : Coins γ δ ℕ} (h : Padded n I t) : Padded n I (move cfg old new r t) := by
  have out {i : ℕ} (hi : n ≤ i) : i ∉ cfg.S :=
    fun hm => (not_lt.mpr hi) (lt_of_lt_of_le (mem_range.mp (geom.selected hm)) cover)
  constructor
  · intro j i hi
    obtain ⟨hu,hw,hu',hw',ha,hb⟩ := dealersOutside cfg.m cfg.p cfg.P (r j) (t.gate j) (out hi)
    exact (Tape.ext hu hw ha hb hu' hw').trans (h.gates j i hi)
  · intro j i hi
    simp only [move, Pi.add_apply,solveOutside (out hi),add_zero,h.pads j i hi]
  · intro i hi
    have zero : signedLift cfg.p cfg.D (old.input i - old.input i) = 0 :=
      terminalFinal geom.positive geom.odd (Int.ModEq.refl _)
    simp only [move, translateInput, fixed i hi, zero, h.inputs i hi]
    simp

theorem unpack_pack_move (geom : Geometry cfg) (cover : cfg.m+1 ≤ n)
    (fixed : ∀ i, I ≤ i → new.input i = old.input i) (r : γ → ℕ → Tape)
    (w : Slot γ δ n I → ℤ) :
    unpack (pack n I (move cfg old new r (unpack w))) = move cfg old new r (unpack w) :=
  unpack_pack (padded_move geom cover fixed r (padded w))

theorem replay (geom : Geometry cfg) (cover : cfg.m+1 ≤ n)
    (fixed : ∀ i, I ≤ i → new.input i = old.input i) {r : γ → ℕ → Tape}
    (legal : Legal cfg old new r) (w : Slot γ δ n I → ℤ) :
    pack n I (move cfg new old (-r) (unpack (pack n I (move cfg old new r (unpack w))))) = w := by
  rw [unpack_pack_move geom cover fixed, Distribution.reverse geom legal, pack_unpack]


/-- Each group uses the ordinary low mask, the two wide quotients and
the three independent auxiliary draws in their prescribed order. -/
def radius (R L : ℕ) (a : δ → ℕ) : Slot γ δ n I → ℕ
  | .inl (_,_,k) => match k with
    | 0 => R * L^5
    | 1 => R^2 * L^64
    | 2 => R * L^14
    | 3 => R * L^14
    | 4 => R * L^14
    | _ => R^2 * L^64
  | .inr (.inl (j,_)) => R * L^(a j+4)
  | .inr (.inr _) => R * L^5

variable {R L : ℕ} {a : δ → ℕ}

theorem radius_pos (hr : 1 ≤ R) (hl : 2 ≤ L) (a : δ → ℕ) (i : Slot γ δ n I) :
    0 < radius R L a i := by
  have s : 0 < R * L^5 := by positivity
  have l : 0 < R * L^14 := by positivity
  have w : 0 < R^2 * L^64 := by positivity
  rcases i with ⟨j,i,k⟩ | (⟨j,i⟩ | i)
  · fin_cases k <;> first | exact s | exact l | exact w
  · simp only [radius]; positivity
  · exact s

theorem radius_dvd (R L : ℕ) (a : δ → ℕ) (i : Slot γ δ n I) : L ∣ radius R L a i := by
  have any (x u : ℕ) : L ∣ x * L^(u+1) := by
    rw [pow_succ,← mul_assoc]
    exact dvd_mul_left _ _
  rcases i with ⟨j,i,k⟩ | (⟨j,i⟩ | i)
  · fin_cases k
    · exact any R 4
    · exact any (R^2) 63
    · exact any R 13
    · exact any R 13
    · exact any R 13
    · exact any (R^2) 63
  · exact any R (a j + 3)
  · exact any R 4

private theorem margin (R : ℕ) (hl : 2 ≤ L) {u v : ℕ} (h : u+1 ≤ v) :
    (R : ℤ) * (L : ℤ)^u ≤ ((R * L^v / L : ℕ) : ℤ) := by
  rw [Int.natCast_ediv]
  apply (Int.le_ediv_iff_mul_le (by omega : 0 < (L:ℤ))).mpr
  norm_cast
  rw [mul_assoc,← pow_succ]
  exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega) h)

/-- The one-step margin used in the counting theorem, in the order
source minus target required by the finite-box representation. -/
theorem close (hl : 2 ≤ L) {t v : Coins γ δ ℕ}
    (b : Bounds (R : ℤ) (L : ℤ) a t v) (i : Slot γ δ n I) :
    |pack n I t i - pack n I v i| ≤ ((radius R L a i / L : ℕ) : ℤ) := by
  have small := margin R hl (u := 3) (v := 5) (by decide)
  have large := margin R hl (u := 11) (v := 14) (by decide)
  have wide := margin (R^2) hl (u := 54) (v := 64) (by decide)
  rw [Nat.cast_pow] at wide
  rw [abs_sub_comm]
  rcases i with ⟨j,i,k⟩ | (⟨j,i⟩ | i)
  · have d := b.gates j i.val
    fin_cases k
    · exact d.main.trans small
    · exact d.mainQuotient.trans wide
    · exact d.a.trans large
    · exact d.b.trans large
    · exact d.aux.trans large
    · exact d.auxQuotient.trans wide
  · exact (b.pads j i.val).trans (margin R hl (u := a j + 3) (v := a j + 4) le_rfl)
  · exact (b.inputs i.val).trans small


/-- The four pad lists cover inputs, the ordinary low masks, the two
auxiliary factors jointly, and the auxiliary low masks. -/
def padGroups (h I g s : ℕ) : ℕ :=
  (privatePads s I ⌈/⌉ h) + (privatePads s g ⌈/⌉ h) +
  (privatePads s (2*g) ⌈/⌉ h) + (privatePads s g ⌈/⌉ h)

section Counting
variable [Fintype γ] [Fintype δ] {t g N s : ℕ}

theorem card (γ δ : Type) [Fintype γ] [Fintype δ] (n I : ℕ) :
    Fintype.card (Slot γ δ n I) =
      Fintype.card γ * (n*6) + (Fintype.card δ * n + I) := by
  simp only [Slot,Fintype.card_sum,Fintype.card_prod,Fintype.card_fin]

theorem count (hg : Fintype.card γ ≤ g ⌈/⌉ (n-t))
    (hd : Fintype.card δ ≤ padGroups (n-t) I g s) :
    Fintype.card (Slot γ δ n I) ≤ integerDraws n t I g s := by
  rw [card]
  refine (Nat.add_le_add (Nat.mul_le_mul_right _ hg)
    (Nat.add_le_add_right (Nat.mul_le_mul_right _ hd) _)).trans_eq ?_
  unfold integerDraws dealerDraws padGroups
  ring

theorem count_le (hg : Fintype.card γ ≤ g ⌈/⌉ (n-t))
    (hd : Fintype.card δ ≤ padGroups (n-t) I g s)
    (ht : 2*t < n) (hs : n ≤ s) (hN : I+g ≤ N) :
    Fintype.card (Slot γ δ n I) ≤ 2^12 * (N+s)^2 :=
  (count hg hd).trans (integerDraws_le ht hs hN)

end Counting

/-- Using exactly the prescribed numbers of complete and partial groups
gives the exact integer-draw count in the budget. -/
theorem fullCount (n t I g s : ℕ) :
    Fintype.card (Slot (Fin (g ⌈/⌉ (n-t))) (Fin (padGroups (n-t) I g s)) n I) =
    integerDraws n t I g s := by
  rw [card,Fintype.card_fin,Fintype.card_fin]
  unfold integerDraws dealerDraws padGroups
  ring

end
end CRTActive.Slots
