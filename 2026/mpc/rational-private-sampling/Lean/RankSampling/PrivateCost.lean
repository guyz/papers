import RankSampling.Window
import RankSampling.Privacy

/-! Exact depth and rank reduction with passive transcript simulation. -/
noncomputable section
namespace RankSampling
variable {K I J L : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
  [Fintype I] [Fintype J] [Nonempty I] [Nonempty J] [Fintype L]
  [DecidableEq I] [DecidableEq J] [DecidableEq L] {P : I → J → K} {e : J ↪ L}
  {r B b k t : ℕ}

def channel (e : J ↪ L) (P : I → J → K) :=
  table (weight e P) (aliceTest e P) (bobTest e)

theorem private_protocol (hd : Fintype.card L = 2^depth I J)
    (hn : ∀ i j, 0 ≤ P i j) (hP : ∑ i, ∑ j, P i j = 1) :
    PrivateBits (channel e P) B ↔ Protocol e P B := by
  obtain ⟨r,hr,hmin,_⟩ := minimum hn
  have feasible := (exact_cost (e := e) hd hP hr hmin).mpr le_rfl
  obtain ⟨hf,hg⟩ := test_pos feasible
  have eq : target e P = expect (weight e P) := funext (target_weights e P)
  unfold Protocol
  rw [eq]
  exact private_iff (i₀ := none) (j₀ := none) (fun _ => rfl) (fun _ => rfl) hf hg

theorem private_exact (hd : Fintype.card L = 2^depth I J)
    (hP : ∑ i, ∑ j, P i j = 1) (hr : LowRank P r) (hmin : ∀ k, LowRank P k → r ≤ k) :
    PrivateBits (channel e P) B ↔ 2 + depth I J + Nat.clog 2 r ≤ B :=
  (private_protocol hd hr.coeff hP).trans (protocol_exact hd hP hr hmin)

variable {e' : (J ⊕ Fin t) ↪ L}

theorem private_reduction (hd : Fintype.card L = 2^depth (I ⊕ Fin t) (J ⊕ Fin t))
    (hn : ∀ i j, 0 ≤ P i j) (ht : 0 < t) (hb : 2^b = k+t) :
    PrivateBits (channel e' (padded P t)) (2 + depth (I ⊕ Fin t) (J ⊕ Fin t) + b) ↔
      LowRank P k :=
  (private_protocol hd (fun i j => div_nonneg (diag_nonneg hn t i j) (diag_pos hn ht).le)
    (padded_total hn ht)).trans (protocol_reduction hd hn ht hb)

theorem private_one_bit (hd : Fintype.card L = 2^depth (I ⊕ Fin t) (J ⊕ Fin t))
    (hn : ∀ i j, 0 ≤ P i j) (hne : ∃ i j, P i j ≠ 0)
    (ht : 0 < t) (hb : 2^b = k+t) (hk : k ≤ t) (hm : Fintype.card I ≤ 2^b) :
    let cost := 2 + depth (I ⊕ Fin t) (J ⊕ Fin t) + b
    PrivateBits (channel e' (padded P t)) B ↔ cost+1 ≤ B ∨ (cost ≤ B ∧ LowRank P k) :=
  (private_protocol hd (fun i j => div_nonneg (diag_nonneg hn t i j) (diag_pos hn ht).le)
    (padded_total hn ht)).trans (one_bit hd hn hne ht hb hk hm)

end RankSampling
