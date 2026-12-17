module
public import Strong23.Separation

/-! Incidence equations for three independent inputs and the local survivor rules. -/
@[expose] public section
noncomputable section
namespace Strong23
open Fintype
variable {P S V F Ω H Q J : Type} [Fintype V] [DecidableEq V]
    [Field J] [Fintype H] [DecidableEq Q] {g : Graph H V} {root : V}

def fullEquation (a : Labels H J) (x y z : Input H Q) : J :=
  ∑ k, ((a k).1 * label J (x k).1 (y k).1 + (a k).2.1 * label J (x k).2 (z k).1 +
    (a k).2.2 * label J (y k).2 (z k).2)

def repeatZ (z : Diagonal H Q) : Input H Q := fun k => (col (z k), col (z k))

theorem incidenceSum (g : Graph H V) (x y z : Input H Q) :
    (∑ v, fullEquation (g.incidence J v) x y z) = 0 := by
  have e (a : V) : (∑ v, Graph.unitAt J v a) = 1 := by simp [Graph.unitAt]
  unfold fullEquation
  rw [Finset.sum_comm]
  simp only [Graph.incidence, Graph.grad, Finset.sum_add_distrib, ← Finset.sum_mul,
    Finset.sum_sub_distrib, e, sub_self, zero_mul, add_zero, Finset.sum_const_zero]

theorem violationExists (g : Graph H V) (root : V) (x y z : Input H Q) :
    ∃ v, fullEquation (g.incidence J v) x y z ≠ Graph.unitAt J v root := by
  by_contra! e
  have h := incidenceSum (J := J) g x y z
  simp [e, Graph.unitAt] at h

/-- A local record uses only the symbols on incident edges. Values at the unused
positions of x,y,z can be filled arbitrarily. Other players omit at least one label. -/
inductive Role (g : Graph H V) (root : V) (J Q : Type) [Field J] [DecidableEq Q] where
  | tuple (v : V) (x y z : Input H Q)
      (bad : fullEquation (g.incidence J v) x y z ≠ Graph.unitAt J v root)
  | other (a b c : Prop) (missing : ¬(a ∧ b ∧ c))

namespace Role
def vertex : Role g root J Q → V
  | .tuple v _ _ _ _ => v
  | .other .. => root

def X : Role g root J Q → Input H Q → Prop
  | .tuple v x _ _ _, u => ∀ k,
    ((g.incidence J v k).1 ≠ 0 → (u k).1 = (x k).1) ∧
    ((g.incidence J v k).2.1 ≠ 0 → (u k).2 = (x k).2)
  | .other a _ _ _, _ => a

def Y : Role g root J Q → Input H Q → Prop
  | .tuple v _ y _ _, u => ∀ k,
    ((g.incidence J v k).1 ≠ 0 → (u k).1 = (y k).1) ∧
    ((g.incidence J v k).2.2 ≠ 0 → (u k).2 = (y k).2)
  | .other _ b _ _, _ => b

def Z : Role g root J Q → Input H Q → Prop
  | .tuple v _ _ z _, u => ∀ k,
    ((g.incidence J v k).2.1 ≠ 0 → (u k).1 = (z k).1) ∧
    ((g.incidence J v k).2.2 ≠ 0 → (u k).2 = (z k).2)
  | .other _ _ c _, _ => c

/-- For the exceptional triple of labels, any three assignments have a common tuple. -/
theorem common (g : Graph H V) (root : V) (x y z : Input H Q) :
    ∃ r : Role g root J Q, r.X x ∧ r.Y y ∧ r.Z z := by
  obtain ⟨v,hv⟩ := violationExists (J := J) g root x y z
  exact ⟨.tuple v x y z hv, by simp [X,Y,Z]⟩

omit [Fintype V] [Fintype H] [DecidableEq V] in
theorem localTerm {x y u w : Symb Q} (a : J)
    (hx : a ≠ 0 → x = u) (hy : a ≠ 0 → y = w) :
    a * label J x y = a * label J u w := by
  by_cases h : a = 0
  · simp [h]
  · rw [hx h,hy h]

omit [Fintype V] in
theorem bad (r : Role g root J Q) (x y z : Input H Q)
    (hx : r.X x) (hy : r.Y y) (hz : r.Z z) :
    fullEquation (g.incidence J r.vertex) x y z ≠ Graph.unitAt J r.vertex root := by
  cases r with
  | other _ _ _ hn => exact False.elim (hn ⟨hx,hy,hz⟩)
  | tuple v u w l h =>
    have e : fullEquation (g.incidence J v) x y z = fullEquation (g.incidence J v) u w l := by
      unfold fullEquation
      refine Fintype.sum_congr _ _ fun k => ?_
      exact congrArg₂ (· + ·) (congrArg₂ (· + ·)
        (localTerm _ (hx k).1 (hy k).1) (localTerm _ (hx k).2 (hz k).1))
        (localTerm _ (hy k).2 (hz k).2)
    exact e ▸ h

variable [Fintype P] [Fintype S] [Field F] {I : P → Type} [∀ p, Fintype (I p)]
abbrev Protocol (roles : P → Role g root J Q) (S F Ω : Type) [Fintype S] [Field F]
    (I : P → Type) [∀ p, Fintype (I p)] :=
  Dealer P S (Input H Q) (Input H Q) (Diagonal H Q) F Ω I
    (fun p => (roles p).X) (fun p => (roles p).Y) (fun p z => (roles p).Z (repeatZ z))

def protocolCopy (roles : P → Role g root J Q) (d : Protocol roles S F Ω I) :
    Copy g root J Q P S F Ω I where
  U p := (roles p).X
  V' p := (roles p).Y
  W p z := (roles p).Z (repeatZ z)
  vertex p := (roles p).vertex
  bad p x y z hx hy hz := (roles p).bad x y (repeatZ z) hx hy hz
  dealer := d

end Role
variable [Fintype P] [Fintype S] [DecidableEq S] [Field F]
    [Fintype Q] [DecidableEq H] {I : P → Type} [∀ p, Fintype (I p)]

/-- Main finite theorem. The two restricted dealers can even be different, provided
the players, packing length and coordinate sets coincide. -/
theorem policyBound {t : ℕ} (cg : g.Cuts t)
    (ht : 4 ≤ t) (hh : card H ≤ 640000000 * (t+1)) (hq : card Q + 1 = 2^160)
    (B : P → Role g root (ZMod 2) Q) (T : P → Role g root (ZMod 3) Q)
    (d₂ : Role.Protocol B S F Ω I) (d₃ : Role.Protocol T S F Ω I) (r : Ω) :
    2^(38*t-122) * card S ≤ ∑ p, card (I p) :=
  separation (Role.protocolCopy B d₂) (Role.protocolCopy T d₃) r cg ht hh hq

end Strong23
