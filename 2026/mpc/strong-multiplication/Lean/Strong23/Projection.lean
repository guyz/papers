module
public import Strong23.Rank

/-! Contraction along the common third list, including the full weighted sum. -/
@[expose] public section
noncomputable section
namespace Strong23
variable {K X Y Z D A H : Type} [Field K] [Fintype X] [Fintype Y] [Fintype Z]
  [DecidableEq D] [Fintype A] [Zero A] [DecidableEq A] [Fintype H] [DecidableEq H]

def test (L : X → K) (R : Y → K) (W : X → Y → Z → K) : K :=
  ∑ x, ∑ y, L x * R y * ∑ z, W x y z

def copies (L : D → X → K) (d : H → D) (x : H → X) : K :=
  ∏ k, L (d k) (x k)

def tensor (B : A → X → Y → Z → K) (a : H → A)
    (x : H → X) (y : H → Y) (z : H → Z) : K := ∏ k, B (a k) (x k) (y k) (z k)

omit [DecidableEq D] [Fintype A] [Zero A] [DecidableEq A] in
theorem testTensor (L : D → X → K) (R : D → Y → K) (B : A → X → Y → Z → K)
    (a : H → A) (i j : H → D) :
    test (copies L i) (copies R j) (tensor B a) =
    ∏ k, test (L (i k)) (R (j k)) (B (a k)) := by
  simp only [test, copies, tensor, Fintype.prod_sum, Finset.prod_mul_distrib]

def witness (B : A → X → Y → Z → K) (d : (H → A) → K)
    (x : H → X) (y : H → Y) (z : H → Z) : K :=
  ∑ a, d a * tensor B a x y z

omit [Zero A] [DecidableEq A] in
theorem linearTest (L : X → K) (R : Y → K) (B : A → X → Y → Z → K) (d : A → K) :
    test L R (fun x y z => ∑ a, d a * B a x y z) = ∑ a, d a * test L R (B a) := by
  simp only [test, Finset.mul_sum]
  symm
  rw [Finset.sum_comm]
  refine Fintype.sum_congr _ _ fun x => ?_
  rw [Finset.sum_comm]
  refine Fintype.sum_congr _ _ fun y => ?_
  rw [Finset.sum_comm]
  exact Fintype.sum_congr _ _ fun z => Fintype.sum_congr _ _ fun a => by ring

/-- A single trio of edges suffices. All other coefficients are arbitrary. -/
theorem testWitness (L : D → X → K) (R : D → Y → K) (B : A → X → Y → Z → K)
    (h : ∀ a i j, test (L i) (R j) (B a) = if a = 0 then if i = j then 1 else 0 else 0)
    (d : (H → A) → K) (h0 : d 0 = 1) (i j : H → D) :
    test (copies L i) (copies R j) (witness B d) = if i = j then 1 else 0 := by
  unfold witness
  rw [linearTest]
  simp only [testTensor, h, Fintype.prod_ite_zero]
  have h0' : d (fun _ => 0) = 1 := h0
  simp only [← funext_iff, mul_ite, mul_zero, Fintype.sum_ite_eq', h0',
    Finset.prod_const_one, mul_one]
end Strong23
