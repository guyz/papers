module
public import Coin13.Enumeration
public import Coin13.SampledEnd
public import Coin13.ThresholdExponential

@[expose] public section

/-! Finite experiments for empirical extremization. The only two bias bounds
in a Pilot are on the runs that select the largest and smallest estimate.
The expected payoffs may differ from the ideal payoffs by η. -/
namespace Coin13.Reduction
open Sampling Sampling.Cost
noncomputable section

structure Pilot {I : Type} [Fintype I] (μ : I → ℝ) (e : ℝ) where
  Ω : Type
  A : (Ω → ℝ) → ℝ
  law : IsMean A
  X : I → Ω → ℝ
  bounded : ∀ i ω, |X i ω| ≤ 1
  N : ℕ
  positive : 0 < N
  hi : (Fin N → Ω) → I
  lo : (Fin N → Ω) → I
  maximum : ∀ ξ i, emp (X i) ξ ≤ emp (X (hi ξ)) ξ
  minimum : ∀ ξ i, emp (X (lo ξ)) ξ ≤ emp (X i) ξ
  e₀ : ℝ
  η : ℝ
  upper : Iexp A N (fun ξ => A (X (hi ξ))) ≤ 1/2 + e₀
  lower : 1/2 - e₀ ≤ Iexp A N (fun ξ => A (X (lo ξ)))
  implementation : ∀ i, |μ i - A (X i)| ≤ η
  budget : e₀ + 2 * Fintype.card I * (1 / Real.sqrt N) + η ≤ e

theorem Pilot.bound {I : Type} [Fintype I] {μ : I → ℝ} {e : ℝ} (p : Pilot μ e) (i : I) :
    |μ i - 1/2| ≤ e :=
  (Uniform.transfer p.law p.positive p.X p.bounded p.hi p.lo p.maximum p.minimum
    p.upper p.lower μ p.implementation i).trans p.budget

variable {n : ℕ} {T : Fin n → Type} [∀ i, Fintype (T i)] {Msg : Type}
    (P : Protocol (Fin n) T Msg)

abbrev Index (n m : ℕ) := Fin n ⊕ (Fin m × Bool)
abbrev Checks (n m r : ℕ) := (Fin n × Fin n) ⊕ (Fin m × Fin (r+1) × Fin n)

def tests (L : List (Exp (Fin n) T)) (N : ℕ) : Index n L.length → ℝ
  | .inl i => E (P.outH i)
  | .inr (j,b) =>
    let x := L.get j
    P.thrMean x.i x.S x.d (if b then posPart x.g else negPart x.g) N

def disagreements (L : List (Exp (Fin n) T)) : Checks n L.length P.r → ℝ
  | .inl (i,j) => E (fun ω => |P.outH i ω - P.outH j ω|)
  | .inr (k,t,j) =>
    let x := L.get k
    if j ∈ x.S then E (fun ω => |P.outS x.i x.S t ω - P.outS j x.S t ω|) else 0

theorem secure {e δ : ℝ} {N : ℕ} {L : List (Exp (Fin n) T)}
    (h : Pilot (tests P L N) e)
    (hd : Fintype.card (Checks n L.length P.r) * E (disagreements P L) ≤ δ) :
    P.ThrSecure e δ N L := by
  have hn : ∀ k, 0 ≤ disagreements P L k := by
    rintro (⟨i,j⟩|⟨k,t,j⟩)
    · exact E_nonneg (fun _ => abs_nonneg _)
    · simp only [disagreements]
      split_ifs
      · exact E_nonneg (fun _ => abs_nonneg _)
      · exact le_rfl
  have hδ := fun k => (Selection.agreement _ hn k).trans hd
  refine ⟨fun i => h.bound (.inl i),fun i j => hδ (.inl (i,j)),?_,?_⟩
  · intro x hx
    obtain ⟨j,rfl⟩ := List.mem_iff_get.mp hx
    exact ⟨h.bound (.inr (j,true)), h.bound (.inr (j,false))⟩
  · intro x hx t ht j hj
    obtain ⟨k,rfl⟩ := List.mem_iff_get.mp hx
    have hh := hδ (.inr (k,⟨t,by omega⟩,j))
    simpa only [disagreements,ite_eq_left hj] using hh

variable {m : ℕ} (b : Blocks (Fin n) m)

abbrev SampleIndex (r : ℕ) := Unit ⊕ (Table.Index b.X.length b.Y.length r × Bool)
abbrev SampleChecks (r : ℕ) := Fin n ⊕ (Table.Index b.X.length b.Y.length r × Fin (r+1))

def experimentAt (k L : ℕ) := Table.entry (data P b.x) (Growing.order k) (Growing.prob 4 k)
  (theta k) (height P.r) (samples k L) b.x b.y b.z b.X b.Y

def sampledTests (k L : ℕ) : SampleIndex b P.r → ℝ
  | .inl _ => E (P.outH b.x)
  | .inr (i,sign) => Bridge.attackMean P (P.r*L) (experimentAt P b k L i) sign

def mismatch (X : Experiment (Fin n) T) (t : ℕ) :=
  X.A (fun κ => E (fun ω => |P.outS X.i (X.S κ) t ω - P.D (X.S κ) t ω|))

def sampledDisagreements (k L : ℕ) : SampleChecks b P.r → ℝ
  | .inl i => E (fun ω => |P.outH b.x ω - P.outH i ω|)
  | .inr (i,t) => max 0 (mismatch P (experimentAt P b k L i) t)

theorem sampledSecure {k L : ℕ} {e δ : ℝ}
    (h : Pilot (sampledTests P b k L) e)
    (hd : Fintype.card (SampleChecks b P.r) * E (sampledDisagreements P b k L) ≤ δ) :
    Secure P k L b e δ := by
  have hn : ∀ i, 0 ≤ sampledDisagreements P b k L i := by
    rintro (i|⟨j,t⟩)
    · exact E_nonneg (fun _ => abs_nonneg _)
    · exact le_max_left _ _
  have hδ := fun i => (Selection.agreement _ hn i).trans hd
  refine ⟨h.bound (.inl ()),fun i => hδ (.inl i),?_⟩
  intro X hX
  obtain ⟨i,hi⟩ := Table.covers _ _ _ _ _ _ _ _ _ _ _ hX
  change experimentAt P b k L i = X at hi
  subst X
  refine ⟨fun neg => h.bound (.inr (i,neg)),hδ (.inl _),?_⟩
  intro t ht
  exact le_trans (le_max_right _ _) (hδ (.inr (i,⟨t,by omega⟩)))

end
end Coin13.Reduction
