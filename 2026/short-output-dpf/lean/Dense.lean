import Mathlib.Data.ZMod.Basic
import Mathlib.LinearAlgebra.Vandermonde
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Combinatorics.Pigeonhole
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/- Integer geometry for translations with norms in a short interval. -/
namespace Dense
variable {q d : ℕ}
abbrev V (d q : ℕ) := Fin d → Fin q
def embeds (x : V d q) (i : Fin d) : ℤ := (x i).val
def weight (v : V d q) : ℤ := ∑ i, embeds v i ^ 2
def dot (b x : V d q) : ℤ := ∑ i, embeds b i * embeds x i
def changed (x y : V d q) := Finset.univ.filter fun i => x i ≠ y i

theorem small_cast {u v : ℤ} (u0 : 0 ≤ u) (v0 : 0 ≤ v) (uq : u < q) (vq : v < q)
    (e : (u : ZMod q) = ↑v) : u = v := by
  rw [ZMod.intCast_eq_intCast_iff', Int.emod_eq_of_lt u0 uq, Int.emod_eq_of_lt v0 vq] at e
  exact e

theorem no_wrap {x y a b : ℤ} (ha : 0 ≤ a) (ha' : a < q) (lo : y - x ≥ -b)
    (hi : y - x < q - b)
    (cross : (x : ZMod q) + ↑a = ↑y + ↑b) : a = b + (y-x) := by
  apply small_cast ha (by omega) ha' (by omega)
  rw [Int.cast_add, Int.cast_sub]
  apply add_left_cancel (a := (x : ZMod q))
  rw [cross]
  ring

theorem energy (x y a b : V d q)
    (near : ∀ i, -embeds b i ≤ embeds y i - embeds x i ∧
      embeds y i - embeds x i < (q : ℤ) - embeds b i)
    (cross : ∀ i, (embeds x i : ZMod q) + ↑(embeds a i) =
      ↑(embeds y i) + ↑(embeds b i))
    (projection : dot b x = dot b y) :
    weight a - weight b = ∑ i, (embeds y i - embeds x i)^2 := by
  have idn : weight a - weight b =
      2 * (dot b y - dot b x) + ∑ i, (embeds y i - embeds x i)^2 := by
    unfold weight dot
    rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib, Finset.mul_sum,
      ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    have le : 0 ≤ embeds a i := Int.natCast_nonneg _
    have ub : embeds a i < q := Int.ofNat_lt.mpr (a i).isLt
    rw [no_wrap le ub (near i).1 (near i).2 (cross i)]
    ring
  simpa [projection] using idn

theorem count (x y : V d q) :
    ((changed x y).card : ℤ) ≤ ∑ i, (embeds y i - embeds x i)^2 := by
  unfold changed
  rw [← Finset.sum_boole]
  apply Finset.sum_le_sum
  intro i _
  split
  · rename_i h
    have ne : embeds y i ≠ embeds x i := by
      unfold embeds
      exact fun e => h (Fin.ext (Int.ofNat_injective e.symm))
    rcases ne.lt_or_gt with h'|h'
    · have h2 : embeds y i - embeds x i ≤ -1 := by omega
      nlinarith
    · have h2 : embeds y i - embeds x i ≥ 1 := by omega
      nlinarith
  · exact sq_nonneg _

theorem induced {B : ℕ} (x y a b : V d q)
    (near : ∀ i, -embeds b i ≤ embeds y i - embeds x i ∧
      embeds y i - embeds x i < (q : ℤ) - embeds b i)
    (cross : ∀ i, (embeds x i : ZMod q) + ↑(embeds a i) =
      ↑(embeds y i) + ↑(embeds b i))
    (projection : dot b x = dot b y)
    (band : weight a - weight b ≤ B)
    (separate : (changed x y).card ≤ B → x = y) :
    x = y ∧ a = b := by
  have le := count x y
  rw [← energy x y a b near cross projection] at le
  have eq := separate (Int.ofNat_le.mp (le.trans band))
  subst y
  refine ⟨rfl, ?_⟩
  funext i
  have h := add_left_cancel (cross i)
  have same := small_cast (Int.natCast_nonneg _) (Int.natCast_nonneg _)
    (Int.ofNat_lt.mpr (a i).isLt) (Int.ofNat_lt.mpr (b i).isLt) h
  exact Fin.ext (Int.ofNat_injective same)

section Converse
variable {A B I X : Type} [Fintype A] [Fintype I] [Fintype X]
variable (E : I → A → B → Prop) (t : I) (f : A → X) (decode : X → B → Prop)
  (correct : ∀ i a b, E i a b → (decode (f a) b ↔ i = t))
  (unique : ∀ i j a b, E i a b → E j a b → i = j)
  (left : ∀ a, ∃ b, E t a b)
  (right : ∀ b i, ∃ a, E i a b)

omit [Fintype X] in
include correct unique left right in
theorem fiber_bound [DecidableEq X] (c : X) (hc : c ∈ Set.range f) :
    Fintype.card I - 1 + (Finset.univ.filter (fun a => f a = c)).card ≤ Fintype.card A := by
  classical
  obtain ⟨a0, rfl⟩ := hc
  obtain ⟨b, ht⟩ := left a0
  choose g hg using right b
  have good : decode (f a0) b := (correct t a0 b ht).mpr rfl
  let S : Finset A := Finset.univ.filter fun a => f a = f a0
  have le : (Finset.univ.erase t).card ≤ (Sᶜ).card := by
    apply Finset.card_le_card_of_injOn g
    · intro i hi
      change g i ∈ Sᶜ
      rw [Finset.mem_compl]
      intro hi'
      have same : f (g i) = f a0 := (Finset.mem_filter.mp hi').2
      apply (Finset.mem_erase.mp hi).1
      apply (correct i _ _ (hg i)).mp
      rwa [same]
    · intro i _ j _ h
      exact unique i j _ _ (hg i) (h.symm ▸ hg j)
  rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ,
    Finset.card_compl] at le
  change _ + S.card ≤ _
  have := S.card_le_univ
  omega

include correct unique left right in
theorem tight (size : Fintype.card I = Fintype.card A) :
    Fintype.card I ≤ Fintype.card X := by
  classical
  rw [size]
  apply Fintype.card_le_of_injective f
  intro a a' h
  have le := fiber_bound E t f decode correct unique left right (f a) ⟨a,rfl⟩
  rw [size] at le
  have small : (Finset.univ.filter (fun x => f x = f a)).card ≤ 1 := by omega
  exact Finset.card_le_one.mp small _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _,rfl⟩)
    _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _,h.symm⟩)

end Converse


section Syndrome
variable {K : Type} [Field K] {B : ℕ}
def syndrome (f : Fin d → K) (v : Fin q → K) (x : V d q) (k : Fin B) :=
  ∑ i, v (x i) * f i ^ k.val

theorem separate (f : Fin d → K) (v : Fin q → K)
    (hf : Function.Injective f) (hv : Function.Injective v)
    (x y : V d q) (e : syndrome (B := B) f v x = syndrome f v y)
    (small : (changed x y).card ≤ B) : x = y := by
  let S := changed x y
  let E := S.equivFin.symm
  let u := fun j : Fin S.card => f (E j).val
  let delta := fun i => v (x i) - v (y i)
  have inj : Function.Injective u := fun _ _ eq => E.injective (Subtype.ext (hf eq))
  have z : (fun j : Fin S.card => delta (E j).val) = 0 := by
    apply Matrix.eq_zero_of_forall_pow_sum_mul_pow_eq_zero inj
    intro k
    let funK := fun i => delta i * f i ^ k.val
    calc
      _ = ∑ j : S, funK j.val := Equiv.sum_comp E (fun j => funK j.val)
      _ = ∑ j ∈ S, funK j := Finset.sum_coe_sort S funK
      _ = ∑ j, funK j := by
        apply Finset.sum_subset (Finset.subset_univ _)
        intro i _ out
        have same : x i = y i := by
          by_contra ne
          exact out (Finset.mem_filter.mpr ⟨Finset.mem_univ _,ne⟩)
        simp [funK,delta,same]
      _ = 0 := by
        have eq := congrFun e (Fin.castLE small k)
        unfold syndrome at eq
        simp only [funK,delta,sub_mul, Finset.sum_sub_distrib]
        exact sub_eq_zero.mpr eq
  funext i
  by_contra ne
  have mem : i ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _,ne⟩
  have zero := congrFun z (E.symm ⟨i,mem⟩)
  have zz : v (x i) - v (y i) = 0 := by simpa [delta] using zero
  exact ne (hv (sub_eq_zero.mp zz))

def width (b : Fin q) := min (b.val+1) (q-b.val)

theorem interval (x y b : Fin q) {L : ℕ} (pos : 0 < L) (bound : L ≤ width b)
    (same : x.val / L = y.val / L) :
    -(b.val : ℤ) ≤ y.val - (x.val : ℤ) ∧ y.val - (x.val : ℤ) < q - (b.val : ℤ) := by
  unfold width at bound
  have x1 := Nat.div_mul_le_self x.val L
  have x2 := Nat.lt_div_mul_add (a := x.val) pos
  have y1 := Nat.div_mul_le_self y.val L
  have y2 := Nat.lt_div_mul_add (a := y.val) pos
  rw [same] at x1 x2
  omega

theorem cell (f : Fin d → K) (v : Fin q → K)
    (hf : Function.Injective f) (hv : Function.Injective v)
    (x y a b : V d q) (L : Fin d → ℕ)
    (lengths : ∀ i, 0 < L i ∧ L i ≤ width (b i))
    (band : weight a - weight b ≤ B)
    (buckets : ∀ i, (x i).val / L i = (y i).val / L i)
    (projection : dot b x = dot b y)
    (moments : syndrome (B := B) f v x = syndrome f v y)
    (cross : ∀ i, (embeds x i : ZMod q) + ↑(embeds a i) =
      ↑(embeds y i) + ↑(embeds b i)) :
    x = y ∧ a = b :=
  induced x y a b (fun i => interval (x i) (y i) (b i) (lengths i).1 (lengths i).2
    (buckets i)) cross projection band (separate f v hf hv x y moments)
end Syndrome

section Offset

theorem mean {m : ℕ} [NeZero m] (cost : Fin d → Fin m → ℕ)
    (bounds : ∀ i, ∑ t, cost i t ≤ 5 * m) :
    ∃ t, ∑ i, cost i t ≤ 5 * d := by
  by_contra! h
  have less : (∑ _t : Fin m, 5 * d) < ∑ t, ∑ i, cost i t :=
    Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty (fun t _ => h t)
  have upper : (∑ t, ∑ i, cost i t) ≤ ∑ _i : Fin d, 5 * m := by
    rw [Finset.sum_comm]
    exact Finset.sum_le_sum (fun i _ => bounds i)
  have f := less.trans_le upper
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] at f
  exact lt_irrefl _ (show m * (5*d) < m * (5*d) by
    calc
      _ < d * (5 * m) := f
      _ = _ := by ring)

theorem recover (x y : Fin d → ZMod q) (a b : ZMod q)
    (equal : ∀ i, x i + a = y i + b) (last : a = b) : x = y := by
  subst b
  funext i
  exact add_right_cancel (equal i)

theorem offset_cell {P : ℕ} (budget : d * q ^ 2 ≤ P)
    (x y a b : V d q) (L : Fin d → ℕ)
    (lengths : ∀ i, 0 < L i ∧ L i ≤ width (b i))
    (buckets : ∀ i, (x i).val / L i = (y i).val / L i)
    (u v : ZMod P)
    (score : u - 2 * (dot b x : ZMod P) = v - 2 * (dot b y : ZMod P))
    (last : u + (weight a : ZMod P) = v + (weight b : ZMod P))
    (cross : ∀ i, (embeds x i : ZMod q) + ↑(embeds a i) =
      ↑(embeds y i) + ↑(embeds b i)) :
    x = y ∧ a = b := by
  have near : ∀ i, -embeds b i ≤ embeds y i - embeds x i ∧
      embeds y i - embeds x i < (q : ℤ) - embeds b i := fun i => interval (x i) (y i) (b i) (lengths i).1 (lengths i).2
    (buckets i)
  have idn : weight a - weight b - 2 * (dot b y - dot b x) =
      ∑ i, (embeds y i - embeds x i)^2 := by
    unfold weight dot
    rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib, Finset.mul_sum,
      ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro i _
    have le : 0 ≤ embeds a i := Int.natCast_nonneg _
    have ub : embeds a i < q := Int.ofNat_lt.mpr (a i).isLt
    rw [no_wrap le ub (near i).1 (near i).2 (cross i)]
    ring
  have zero : ((∑ i, (embeds y i - embeds x i)^2 : ℤ) : ZMod P) = 0 := by
    rw [← idn]
    push_cast
    have he : (weight a : ZMod P) - (weight b : ZMod P) = v-u := by
      apply sub_eq_sub_iff_add_eq_add.mpr
      rw [add_comm, last, add_comm]
    have hz : v-u = 2 * (dot b y : ZMod P) - 2 * (dot b x : ZMod P) := by
      apply sub_eq_sub_iff_add_eq_add.mpr
      rw [add_comm _ u]
      exact sub_eq_sub_iff_add_eq_add.mp score.symm
    rw [he, hz]
    ring
  by_cases dd : Nonempty (Fin d)
  · have upper : (∑ i, (embeds y i - embeds x i)^2) < (P : ℤ) := by
      have tot : (∑ _i : Fin d, (q : ℤ)^2) = (d : ℤ) * q^2 := by simp
      refine lt_of_lt_of_le ?_ (show (d : ℤ) * q^2 ≤ P by exact_mod_cast budget)
      rw [← tot]
      apply Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty
      intro i _
      have lx : 0 ≤ embeds x i := Int.natCast_nonneg _
      have ux : embeds x i < q := Int.ofNat_lt.mpr (x i).isLt
      have ly : 0 ≤ embeds y i := Int.natCast_nonneg _
      have uy : embeds y i < q := Int.ofNat_lt.mpr (y i).isLt
      nlinarith [mul_pos (show (0 : ℤ) < q - (embeds y i - embeds x i) by omega)
        (show (0 : ℤ) < q + (embeds y i - embeds x i) by omega)]
    have nn : 0 ≤ ∑ i, (embeds y i - embeds x i)^2 :=
      Finset.sum_nonneg (fun i _ => sq_nonneg _)
    have z := small_cast nn (show (0 : ℤ) ≤ 0 by omega) upper
      (show (0 : ℤ) < P by omega) (by simpa using zero)
    have cc := count x y
    have eq : x = y := by
      funext i
      by_contra e
      have pos : 0 < (changed x y).card :=
        Finset.card_pos.mpr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _,e⟩⟩
      omega
    subst y
    refine ⟨rfl, ?_⟩
    funext i
    have h := no_wrap (a := embeds a i) (Int.natCast_nonneg _)
      (Int.ofNat_lt.mpr (a i).isLt) (near i).1 (near i).2 (cross i)
    rw [sub_self, add_zero] at h
    exact Fin.ext (Int.ofNat_injective h)
  · exact ⟨funext fun i => (dd ⟨i⟩).elim,funext fun i => (dd ⟨i⟩).elim⟩

end Offset

end Dense

#print axioms Dense.small_cast
#print axioms Dense.no_wrap
#print axioms Dense.energy
#print axioms Dense.count
#print axioms Dense.induced
#print axioms Dense.fiber_bound
#print axioms Dense.tight
#print axioms Dense.separate
#print axioms Dense.interval
#print axioms Dense.cell

#print axioms Dense.mean
#print axioms Dense.recover
#print axioms Dense.offset_cell
