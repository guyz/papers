module
public import Coin13.Paths
public import Coin13.LayerCake

@[expose] public section

/-!
# Broadcast protocols and fail-stop deviations

A concrete finite model of an `r`-round coin-flipping protocol over synchronous broadcast
with independent private tapes and no setup, the fail-stop deviations used by the lower
bound, and the derivation of the observable-deviation lemma (Lemma `observable` of the
paper) from a bias bound against those deviations and an agreement bound.
-/

namespace Coin13

open Finset

/-- A synchronous broadcast protocol with `r` rounds.  Party `i` holds a private tape in
`T i`.  In every round each party broadcasts a message computed from its tape and the
broadcasts of the earlier rounds; a silent party shows up as `none`.  A transcript is the
list of rounds, most recent first.  After the last round each party outputs a bit computed
from its tape and the transcript, whatever the transcript looks like. -/
structure Protocol (ι : Type*) (T : ι → Type*) (Msg : Type*) where
  /-- number of rounds -/
  r : ℕ
  /-- next-message function -/
  send : (i : ι) → T i → List (ι → Option Msg) → Msg
  /-- output function -/
  out : (i : ι) → T i → List (ι → Option Msg) → Bool

namespace Protocol

variable {ι : Type*} [LinearOrder ι] {T : ι → Type*}
  {Msg : Type*} (P : Protocol ι T Msg)

/-- The honest transcript after `s` rounds. -/
def hon (ω : ∀ i, T i) : ℕ → List (ι → Option Msg)
  | 0 => []
  | s + 1 => (fun j => some (P.send j (ω j) (hon ω s))) :: hon ω s

/-- The transcript after `s` rounds when the parties outside `S` follow the protocol for the
first `t` rounds and are silent afterwards, while the parties in `S` follow the protocol
throughout. -/
def run (ω : ∀ i, T i) (S : Finset ι) (t : ℕ) : ℕ → List (ι → Option Msg)
  | 0 => []
  | s + 1 =>
    (fun j => if j ∈ S ∨ s < t then some (P.send j (ω j) (run ω S t s)) else none)
      :: run ω S t s

theorem run_eq_hon (ω : ∀ i, T i) (S : Finset ι) (t : ℕ) :
    ∀ s, s ≤ t → P.run ω S t s = P.hon ω s := by
  intro s
  induction s with
  | zero => intro _; rfl
  | succ s ih =>
    intro hs
    have hlt : s < t := hs
    simp only [run, hon, ih (Nat.le_of_lt hlt), hlt, or_true, ite_true]

/-- The public prefixes through round `s` coincide. -/
def same (s : ℕ) (ω ω' : ∀ i, T i) : Prop := P.hon ω s = P.hon ω' s

omit [LinearOrder ι] in
theorem same_mono {s t : ℕ} {ω ω' : ∀ i, T i} (hst : s ≤ t) (h : P.same t ω ω') :
    P.same s ω ω' := by
  induction t with
  | zero =>
    have : s = 0 := Nat.le_zero.mp hst
    subst this
    exact h
  | succ t ih =>
    rcases Nat.eq_or_lt_of_le hst with rfl | hlt
    · exact h
    · refine ih (Nat.lt_succ_iff.mp hlt) ?_
      have h' : (fun j => some (P.send j (ω j) (P.hon ω t))) :: P.hon ω t
          = (fun j => some (P.send j (ω' j) (P.hon ω' t))) :: P.hon ω' t := h
      exact (List.cons.inj h').2

/-- The continuation after a cutoff only depends on the tapes of the surviving set and on
the honest public prefix through the cutoff. -/
theorem run_local {ω ω' : ∀ i, T i} {S : Finset ι} {t : ℕ} (hS : ∀ j ∈ S, ω j = ω' j)
    (ht : P.same t ω ω') : ∀ s, P.run ω S t s = P.run ω' S t s := by
  intro s
  induction s with
  | zero => rfl
  | succ s ih =>
    by_cases hst : s < t
    · rw [P.run_eq_hon ω S t (s + 1) hst, P.run_eq_hon ω' S t (s + 1) hst]
      exact P.same_mono hst ht
    · simp only [run, ih]
      congr 1
      funext j
      by_cases hj : j ∈ S
      · simp only [hj, true_or, ite_true, hS j hj]
      · simp only [hj, hst, or_self, ite_false]

/-- Output bit of party `i` when the parties outside `S` fall silent after `t` rounds. -/
noncomputable def outS (i : ι) (S : Finset ι) (t : ℕ) (ω : ∀ i, T i) : ℝ :=
  if P.out i (ω i) (P.run ω S t P.r) then 1 else 0

/-- Output bit of party `i` in the honest execution. -/
noncomputable def outH (i : ι) (ω : ∀ i, T i) : ℝ :=
  if P.out i (ω i) (P.hon ω P.r) then 1 else 0

theorem outS_r (i : ι) (S : Finset ι) (ω : ∀ i, T i) : P.outS i S P.r ω = P.outH i ω := by
  unfold outS outH
  rw [P.run_eq_hon ω S P.r P.r le_rfl]

theorem outS_bit (i : ι) (S : Finset ι) (t : ℕ) (ω : ∀ i, T i) :
    P.outS i S t ω = 0 ∨ P.outS i S t ω = 1 := by
  unfold outS
  split_ifs
  · exact Or.inr rfl
  · exact Or.inl rfl

omit [LinearOrder ι] in
theorem outH_bit (i : ι) (ω : ∀ i, T i) : P.outH i ω = 0 ∨ P.outH i ω = 1 := by
  unfold outH
  split_ifs
  · exact Or.inr rfl
  · exact Or.inl rfl

theorem abs_outS_sub_le (i j : ι) (S S' : Finset ι) (t t' : ℕ) (ω : ∀ i, T i) :
    |P.outS i S t ω - P.outS j S' t' ω| ≤ 1 := by
  rcases P.outS_bit i S t ω with h | h <;> rcases P.outS_bit j S' t' ω with h' | h' <;>
    rw [h, h'] <;> norm_num

theorem outS_local (i : ι) {S : Finset ι} (hi : i ∈ S) {t : ℕ} {ω ω' : ∀ i, T i}
    (hS : ∀ j ∈ S, ω j = ω' j) (ht : P.same t ω ω') : P.outS i S t ω = P.outS i S t ω' := by
  unfold outS
  rw [P.run_local hS ht P.r, hS i hi]

/-- The fallback output `D_{S,t}`: the bit output by the least member of `S` when the
parties outside `S` fall silent after `t` completed rounds. -/
noncomputable def D (S : Finset ι) (t : ℕ) (ω : ∀ i, T i) : ℝ :=
  if h : S.Nonempty then P.outS (S.min' h) S t ω else 0

theorem D_eq {S : Finset ι} (h : S.Nonempty) (t : ℕ) (ω : ∀ i, T i) :
    P.D S t ω = P.outS (S.min' h) S t ω := by
  unfold D
  simp only [h, dite_true]

/-- Output of the honest party `i` under the fail-stop deviation `(S, d, A)` of the
coalition of all other parties.  The coalition follows the protocol until the round `s + 1`
at which the event `A s` occurs, and then silences the parties outside `S`: from that round
on if `d = 1` (the cutoff is `s`), from the next round on if `d = 0` (the cutoff is `s + 1`).
If no event occurs the execution is honest. -/
noncomputable def attackOut (i : ι) (S : Finset ι) (d : ℕ) (A : ℕ → (∀ i, T i) → Prop)
    (ω : ∀ i, T i) : ℝ :=
  open Classical in
  P.outH i ω + ∑ s ∈ range P.r, if A s ω then P.outS i S (s + 1 - d) ω - P.outH i ω else 0

variable [Fintype ι] [∀ i, Fintype (T i)]

/-- Security against the fail-stop deviations used by the lower bound.

* `bias`: for every honest party `i`, surviving set `S ∋ i`, offset `d ∈ {0,1}` and every
  family of pairwise exclusive stop events `A s` that the coalition of all other parties can
  decide from its tapes and the honest broadcasts through round `s + 1` (a rushing
  adversary), the output of `i` has bias at most `e`.  The empty family is the honest
  execution.
* `agree`: when the parties outside `S` fall silent after a fixed round `t`, any two members
  of `S` disagree with probability at most `δ`.  `S = univ` is the honest execution. -/
structure Secure (e δ : ℝ) : Prop where
  bias : ∀ (i : ι) (S : Finset ι), i ∈ S → ∀ d : ℕ, d ≤ 1 →
    ∀ A : ℕ → (∀ i, T i) → Prop,
      (∀ s, s < P.r → ∀ ω ω', Indist P.same i (s + 1) ω ω' → (A s ω ↔ A s ω')) →
      (∀ ω s s', A s ω → A s' ω → s = s') →
      |E (P.attackOut i S d A) - 1 / 2| ≤ e
  agree : ∀ (S : Finset ι) (t : ℕ), t ≤ P.r → ∀ i ∈ S, ∀ j ∈ S,
    E (fun ω => |P.outS i S t ω - P.outS j S t ω|) ≤ δ

variable {P} {e δ : ℝ}

theorem Secure.bias_hon (h : P.Secure e δ) (i : ι) : |E (P.outH i) - 1 / 2| ≤ e := by
  have := h.bias i {i} (Finset.mem_singleton_self i) 0 (Nat.zero_le 1) (fun _ _ => False)
    (fun _ _ _ _ _ => Iff.rfl) (fun _ _ _ h => h.elim)
  have e1 : P.attackOut i {i} 0 (fun _ _ => False) = P.outH i := by
    funext ω
    simp [attackOut]
  rwa [e1] at this

theorem Secure.e_nonneg (h : P.Secure e δ) (i : ι) : 0 ≤ e :=
  (abs_nonneg _).trans (h.bias_hon i)

theorem Secure.delta_nonneg (h : P.Secure e δ) (i : ι) : 0 ≤ δ :=
  (E_nonneg fun _ => abs_nonneg _).trans
    (h.agree {i} 0 (Nat.zero_le _) i (Finset.mem_singleton_self i) i
      (Finset.mem_singleton_self i))

theorem Secure.agree_hon (h : P.Secure e δ) (i j : ι) :
    E (fun ω => |P.outH i ω - P.outH j ω|) ≤ δ := by
  have := h.agree Finset.univ P.r le_rfl i (Finset.mem_univ i) j (Finset.mem_univ j)
  simpa only [outS_r] using this

/-- Stop events: the deviation changes the expected output by at most `2e`. -/
theorem Secure.event_bound (h : P.Secure e δ) (i : ι) (S : Finset ι) (hi : i ∈ S) (d : ℕ)
    (hd : d ≤ 1) (A : ℕ → (∀ i, T i) → Prop) [∀ s ω, Decidable (A s ω)]
    (hA : ∀ s, s < P.r → ∀ ω ω', Indist P.same i (s + 1) ω ω' → (A s ω ↔ A s ω'))
    (hdisj : ∀ ω s s', A s ω → A s' ω → s = s') :
    |E (fun ω => ∑ s ∈ range P.r,
        if A s ω then P.outS i S (s + 1 - d) ω - P.outH i ω else 0)| ≤ 2 * e := by
  have h1 := h.bias i S hi d hd A hA hdisj
  have h2 := h.bias_hon i
  have e1 : P.attackOut i S d A = fun ω => P.outH i ω + ∑ s ∈ range P.r,
      if A s ω then P.outS i S (s + 1 - d) ω - P.outH i ω else 0 := by
    funext ω
    unfold attackOut
    congr 1
    refine Finset.sum_congr rfl fun s _ => ?_
    congr
  rw [e1, E_add] at h1
  have h1' := abs_le.mp h1
  have h2' := abs_le.mp h2
  rw [abs_le]
  constructor <;> linarith [h1'.1, h1'.2, h2'.1, h2'.2]

/-- Randomized stops: nonnegative weights with total mass at most one that the coalition
can compute online. -/
theorem Secure.weight_bound (h : P.Secure e δ) (i : ι) (S : Finset ι) (hi : i ∈ S) (d : ℕ)
    (hd : d ≤ 1) (w : ℕ → (∀ i, T i) → ℝ) (hw0 : ∀ s ω, 0 ≤ w s ω)
    (hw1 : ∀ ω, ∑ s ∈ range P.r, w s ω ≤ 1)
    (hwobs : ∀ s, s < P.r → Obs P.same i (s + 1) (w s)) :
    |E (fun ω => ∑ s ∈ range P.r,
        (P.outS i S (s + 1 - d) ω - P.outH i ω) * w s ω)| ≤ 2 * e := by
  refine layer_cake P.r (fun s ω => P.outS i S (s + 1 - d) ω - P.outH i ω) w (2 * e) hw0 hw1 ?_
  intro u _ _
  -- partial sums are computable by the coalition
  have hpart : ∀ k, k ≤ P.r → ∀ s, k ≤ s + 1 → ∀ ω ω', Indist P.same i (s + 1) ω ω' →
      ∑ j ∈ range k, w j ω = ∑ j ∈ range k, w j ω' := by
    intro k hk s hks ω ω' hind
    refine Finset.sum_congr rfl fun j hj => ?_
    have hj' := Finset.mem_range.mp hj
    exact hwobs j (by omega) ω ω' ⟨hind.1, P.same_mono (by omega) hind.2⟩
  have hmono : ∀ ω (k k' : ℕ), k ≤ k' →
      ∑ j ∈ range k, w j ω ≤ ∑ j ∈ range k', w j ω := fun ω k k' hkk' =>
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hkk') (fun j _ _ => hw0 j ω)
  have key := h.event_bound i S hi d hd
    (fun s ω => ∑ j ∈ range s, w j ω < u ∧ u ≤ ∑ j ∈ range (s + 1), w j ω)
    (by
      intro s hs ω ω' hind
      rw [hpart s (by omega) s (by omega) ω ω' hind,
        hpart (s + 1) (by omega) s le_rfl ω ω' hind])
    (by
      intro ω s s' hs hs'
      rcases lt_trichotomy s s' with hlt | heq | hgt
      · exact absurd (lt_of_le_of_lt (hs.2.trans (hmono ω (s + 1) s' hlt)) hs'.1)
          (lt_irrefl u)
      · exact heq
      · exact absurd (lt_of_le_of_lt (hs'.2.trans (hmono ω (s' + 1) s hgt)) hs.1)
          (lt_irrefl u))
  have e1 : (fun ω => ∑ s ∈ range P.r, (P.outS i S (s + 1 - d) ω - P.outH i ω) *
        (if ∑ j ∈ range s, w j ω < u ∧ u ≤ ∑ j ∈ range (s + 1), w j ω then 1 else 0))
      = fun ω => ∑ s ∈ range P.r,
        if ∑ j ∈ range s, w j ω < u ∧ u ≤ ∑ j ∈ range (s + 1), w j ω
          then P.outS i S (s + 1 - d) ω - P.outH i ω else 0 := by
    funext ω
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [mul_ite, mul_one, mul_zero]
  rw [e1]
  exact key

/-- Signed tests with total absolute mass at most one. -/
theorem Secure.signed_bound (h : P.Secure e δ) (i : ι) (S : Finset ι) (hi : i ∈ S) (d : ℕ)
    (hd : d ≤ 1) (g : ℕ → (∀ i, T i) → ℝ) (hg : ∀ s, s < P.r → Obs P.same i (s + 1) (g s))
    (hsum : ∀ ω, ∑ s ∈ range P.r, |g s ω| ≤ 1) :
    |E (fun ω => ∑ s ∈ range P.r,
        (P.outS i S (s + 1 - d) ω - P.outH i ω) * g s ω)| ≤ 4 * e := by
  have hpos := h.weight_bound i S hi d hd (fun s ω => max (g s ω) 0)
    (fun s ω => le_max_right _ _)
    (fun ω => (Finset.sum_le_sum fun s _ =>
      max_le (le_abs_self _) (abs_nonneg _)).trans (hsum ω))
    (fun s hs ω ω' hind => by
      show max (g s ω) 0 = max (g s ω') 0
      rw [hg s hs ω ω' hind])
  have hneg := h.weight_bound i S hi d hd (fun s ω => max (-g s ω) 0)
    (fun s ω => le_max_right _ _)
    (fun ω => (Finset.sum_le_sum fun s _ =>
      max_le (neg_le_abs _) (abs_nonneg _)).trans (hsum ω))
    (fun s hs ω ω' hind => by
      show max (-g s ω) 0 = max (-g s ω') 0
      rw [hg s hs ω ω' hind])
  have e1 : (fun ω => ∑ s ∈ range P.r, (P.outS i S (s + 1 - d) ω - P.outH i ω) * g s ω)
      = fun ω => (∑ s ∈ range P.r,
            (P.outS i S (s + 1 - d) ω - P.outH i ω) * max (g s ω) 0)
          - ∑ s ∈ range P.r, (P.outS i S (s + 1 - d) ω - P.outH i ω) * max (-g s ω) 0 := by
    funext ω
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [← mul_sub]
    congr 1
    rcases le_total 0 (g s ω) with h0 | h0
    · rw [max_eq_left h0, max_eq_right (by linarith), sub_zero]
    · rw [max_eq_right h0, max_eq_left (by linarith)]
      ring
  rw [e1, E_sub]
  refine (abs_sub _ _).trans ?_
  linarith



/-- **Lemma `observable`** for the designated output `b = outH i₀` and the fallback outputs
`D`, with `ε = 4e + (r+1)δ`. -/
theorem Secure.obs_bound (h : P.Secure e δ) (i₀ i : ι) (S : Finset ι) (hi : i ∈ S) (d : ℕ)
    (hd : d ≤ 1) (g : ℕ → (∀ i, T i) → ℝ) (hg : ∀ s, s < P.r → Obs P.same i (s + 1) (g s))
    (hsum : ∀ ω, ∑ s ∈ range P.r, |g s ω| ≤ 1) :
    |E (fun ω => ∑ s ∈ range P.r, (P.outH i₀ ω - P.D S (s + 1 - d) ω) * g s ω)|
      ≤ 4 * e + (P.r + 1) * δ := by
  have hne : S.Nonempty := ⟨i, hi⟩
  have hg1 : ∀ s ∈ range P.r, ∀ ω, |g s ω| ≤ 1 := fun s hs ω =>
    (Finset.single_le_sum (f := fun s => |g s ω|) (fun _ _ => abs_nonneg _) hs).trans (hsum ω)
  have hA := h.signed_bound i S hi d hd g hg hsum
  -- replacing the designated output by the output of `i`
  have hB : |E (fun ω => ∑ s ∈ range P.r, (P.outH i₀ ω - P.outH i ω) * g s ω)| ≤ δ := by
    refine (abs_E_le _).trans ((E_mono fun ω => ?_).trans (h.agree_hon i₀ i))
    rw [← Finset.mul_sum, abs_mul]
    calc |P.outH i₀ ω - P.outH i ω| * |∑ s ∈ range P.r, g s ω|
        ≤ |P.outH i₀ ω - P.outH i ω| * 1 :=
          mul_le_mul_of_nonneg_left
            ((Finset.abs_sum_le_sum_abs _ _).trans (hsum ω)) (abs_nonneg _)
      _ = |P.outH i₀ ω - P.outH i ω| := mul_one _
  -- replacing the output of `i` by the output of the least member of `S`
  have hC : |E (fun ω => ∑ s ∈ range P.r,
      (P.outS i S (s + 1 - d) ω - P.outS (S.min' hne) S (s + 1 - d) ω) * g s ω)|
      ≤ P.r * δ := by
    have hpt : ∀ ω, |∑ s ∈ range P.r,
        (P.outS i S (s + 1 - d) ω - P.outS (S.min' hne) S (s + 1 - d) ω) * g s ω|
        ≤ ∑ s ∈ range P.r,
          |P.outS i S (s + 1 - d) ω - P.outS (S.min' hne) S (s + 1 - d) ω| := by
      intro ω
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun s hs => ?_)
      rw [abs_mul]
      exact mul_le_of_le_one_right (abs_nonneg _) (hg1 s hs ω)
    refine (abs_E_le _).trans ((E_mono hpt).trans ?_)
    rw [E_sum]
    calc ∑ s ∈ range P.r, E (fun ω =>
          |P.outS i S (s + 1 - d) ω - P.outS (S.min' hne) S (s + 1 - d) ω|)
        ≤ ∑ _s ∈ range P.r, δ :=
          Finset.sum_le_sum fun s hs =>
            h.agree S (s + 1 - d) (by have := Finset.mem_range.mp hs; omega) i hi
              (S.min' hne) (Finset.min'_mem S hne)
      _ = P.r * δ := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  have e1 : (fun ω => ∑ s ∈ range P.r, (P.outH i₀ ω - P.D S (s + 1 - d) ω) * g s ω)
      = fun ω => (∑ s ∈ range P.r, (P.outH i₀ ω - P.outH i ω) * g s ω)
          - (∑ s ∈ range P.r, (P.outS i S (s + 1 - d) ω - P.outH i ω) * g s ω)
          + ∑ s ∈ range P.r,
            (P.outS i S (s + 1 - d) ω - P.outS (S.min' hne) S (s + 1 - d) ω) * g s ω := by
    funext ω
    rw [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [P.D_eq hne]
    ring
  rw [e1, E_add, E_sub]
  have hA' := abs_le.mp hA
  have hB' := abs_le.mp hB
  have hC' := abs_le.mp hC
  rw [abs_le]
  constructor <;> linarith [hA'.1, hA'.2, hB'.1, hB'.2, hC'.1, hC'.2]

/-- The fallback system of a secure protocol, with designated party `i₀`. -/
noncomputable def Secure.toSystem (h : P.Secure e δ) (i₀ : ι) : System ι T where
  r := P.r
  same := P.same
  same_mono := fun hst hsame => P.same_mono hst hsame
  same_zero := fun _ _ => rfl
  D := P.D
  D_nonneg := by
    intro S t ω
    unfold D
    split_ifs with hS
    · rcases P.outS_bit (S.min' hS) S t ω with h' | h' <;> norm_num [h']
    · exact le_rfl
  D_le_one := by
    intro S t ω
    unfold D
    split_ifs with hS
    · rcases P.outS_bit (S.min' hS) S t ω with h' | h' <;> norm_num [h']
    · exact zero_le_one
  D_local := by
    intro S t ω ω' hS ht
    unfold D
    split_ifs with hne
    · exact P.outS_local (S.min' hne) (Finset.min'_mem S hne) hS ht
    · rfl
  b := P.outH i₀
  b_bit := P.outH_bit i₀
  eps := 4 * e + (P.r + 1) * δ
  delta := δ
  bias := by
    have h1 := h.bias_hon i₀
    have h2 := h.e_nonneg i₀
    have h3 := h.delta_nonneg i₀
    have h4 : (0 : ℝ) ≤ (P.r + 1) * δ := by positivity
    linarith
  obs := fun i S hi d hd g hg hsum => h.obs_bound i₀ i S hi d hd g hg hsum
  terminal := by
    intro S hS
    have := h.agree_hon i₀ (S.min' hS)
    have e1 : (fun ω => |P.outH i₀ ω - P.D S P.r ω|)
        = fun ω => |P.outH i₀ ω - P.outH (S.min' hS) ω| := by
      funext ω
      rw [P.D_eq hS, P.outS_r]
    rw [e1]
    exact this

end Protocol

end Coin13
