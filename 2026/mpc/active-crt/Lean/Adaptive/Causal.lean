module
public import Adaptive.Interaction

/-!
# From a local change of tape to interactive security

The forward implementations store neither the outside decision tree
nor the reference records. Both occur only in the counting proof.
-/
@[expose] public section
noncomputable section
namespace CRTActive.Interaction.Kernel
open Network Replay Finset

variable {n t : ℕ} {Ω H Q A W : Type}
variable (b : Kernel n t Ω H Q A) (T : SetOf n) (w : Ω) (d : Outside n Q A W)

theorem copySkip (U : SetOf n) (v : Ω) (r : SetOf n) (h : H)
    (ok : let c := b.skip T w r h d
          ∀ s z, b.Path T w s z c.roster c.stage → b.read U v s z = b.read T w s z) :
    b.skip U v r h d = b.skip T w r h d := by
  induction d generalizing r h with
  | stop => rfl
  | ask a f ih =>
    cases a with
    | send q =>
      have pair := ok r h (b.skipped T w r h (.ask (.send q) f)).1
      rw [skip,skip,pair]
      exact ih _ _ _ ok
    | expose i =>
      simp only [skip] at ok ⊢
      split
      · rfl
      · rename_i e
        simp only [e,↓reduceIte] at ok
        exact ih _ _ _ ok

theorem copySlice (U : SetOf n) (v : Ω) (k : ℕ)
    (ok : let c := b.slice T w d k
          ∀ s z, b.Path T w s z c.roster c.stage → b.read U v s z = b.read T w s z) :
    b.slice U v d k = b.slice T w d k := by
  induction k with
  | zero => exact b.copySkip T w d U v ∅ b.initial ok
  | succ k ih =>
    have prev := ih fun s z path => ok s z (path.join (b.later T w d k).1)
    rw [slice,prev,slice,more,more]
    split
    · rfl
    · rename_i i f eq
      rw [slice,more,eq] at ok
      exact b.copySkip T w f U v _ _ ok

def Limit (T U : SetOf n) := T ⊆ U ∧ (U.card ≤ t ∨ U = univ)

variable (bad : SetOf n → Finset Ω) (edge : Finset Ω)

/-- One endpoint suffices when its cumulative observation determines
the observations at every preceding activation. -/
structure Change : Prop where
  earlier : ∀ T w r h r' h', b.Path T w r h r' h' → ∀ U v,
    b.read U v r' h' = b.read T w r' h' → b.read U v r h = b.read T w r h
  endpoint : ∀ k ≤ t, ∀ T U w, (b.slice T w d k).roster = T →
    Limit (t := t) T U → w ∉ bad T → w ∉ edge →
    let h := (b.slice T w d k).stage
    let v := b.shift T U h w
    b.read U v T h = b.read T w T h ∧ b.undo T U h v = w

theorem localChange (ch : b.Change d bad edge) : (b.system d bad edge).Local t := by
  let g := b.system d bad edge
  have paired (k : ℕ) (hk : k ≤ t) (a : Point n Ω) (atK : g.atCut k a)
      (ok : g.honest a) :
      let U := g.destination t k a
      let v := g.moved t k a
      (∀ j ≤ k, b.slice U v d j = b.slice a.1 a.2 d j) ∧
        b.undo a.1 U (b.slice a.1 a.2 d k).stage v = a.2 := by
    intro U v
    have old := (b.roster a.1 a.2 d k).symm.trans atK
    have limit : Limit (t := t) a.1 U := by
      dsimp only [U,System.destination]
      split
      · have nex : (g.advance k a).1 = (b.slice a.1 a.2 d (k+1)).roster :=
          b.roster _ _ _ _
        rw [nex]
        refine ⟨?_,Or.inl (b.sliced _ _ _ _).2.1⟩
        rw [(b.later _ _ _ _).2,old]
        cases (b.slice a.1 a.2 d k).req with
        | none => exact Subset.rfl
        | some => exact subset_insert _ _
      · exact ⟨subset_univ _,Or.inr rfl⟩
    obtain ⟨agree,inv⟩ := ch.endpoint k hk a.1 U a.2 old limit ok.1 ok.2
    refine ⟨?_,inv⟩
    intro j hj
    refine b.copySlice _ _ _ _ _ _ ?_
    intro _ r h path
    apply ch.earlier _ _ _ _ _ _ (path.join (b.between _ _ _ hj))
    rw [old]
    exact agree
  constructor
  · intro k hk a atK ok j hj
    have eq := (paired k hk a atK ok).1 j hj
    exact congrArg (fun c : Cursor n H Q A W => Segment.mk c.req c) eq
  · intro k hk a atK ok
    obtain ⟨eq,inv⟩ := paired k hk a atK ok
    change b.undo a.1 (g.destination t k a)
      (b.slice (g.destination t k a) (g.moved t k a) d k).stage (g.moved t k a) = a.2
    rw [eq k le_rfl]
    exact inv

def resume (sim : Bool) (c : Cursor n H Q A W) (w : Ω) : W :=
  match c.rest with
  | .endOf out => out
  | .next i f =>
    let u := insert i c.roster
    f.run (b.step sim) ⟨u,c.stage,if sim then b.shift c.roster u c.stage w else w⟩

theorem forward (sim : Bool) (r : SetOf n) (h : H) :
    d.run (b.step sim) ⟨r,h,w⟩ =
      b.resume sim (b.skip (assignment sim r) w r h d) w := by
  induction d generalizing r h with
  | stop => rfl
  | ask a f ih =>
    cases a with
    | send q => exact ih _ _ _
    | expose i =>
      by_cases e : i ∉ r ∧ r.card < t
      · simp [Driver.run,step,skip,e,resume]
      · simp only [Driver.run,step,skip,e,↓reduceIte]
        exact ih _ _ _

theorem lastSlice (sim : Bool) :
    let c := b.slice T w d t
    c.result = some (b.resume sim c w) := by
  have v := (b.sliced T w d t).2.2
  dsimp only [Cursor.result,resume]
  cases eq : (b.slice T w d t).rest with
  | endOf => rfl
  | next i f =>
    exact False.elim (lt_irrefl _ (v i f eq).2.2)

theorem actual (k : ℕ) : d.run (b.step false) (b.start w) =
    b.resume false (b.slice univ w d k) w := by
  induction k with
  | zero => exact b.forward w d false _ _
  | succ k ih =>
    rw [ih,slice,more]
    cases e : (b.slice univ w d k).rest with
    | endOf => rfl
    | next i f =>
      conv => lhs; unfold resume; rw [e]
      exact b.forward w f false _ _

theorem simulated (ch : b.Change d bad edge) (k : ℕ) (hk : k ≤ t)
    (safe : (b.system d bad edge).safe w k) :
    let a := (b.system d bad edge).pos w k
    d.run (b.step true) (b.start w) = b.resume true (b.slice a.1 a.2 d k) a.2 := by
  let g := b.system d bad edge
  have cert := b.localChange d bad edge ch
  induction k with
  | zero => exact b.forward w d true _ _
  | succ k ih =>
    have earlier : g.safe w k := fun j hj => safe j (by omega)
    let a := g.pos w k
    let c := b.slice a.1 a.2 d k
    have atK : g.atCut k a := g.reached cert (by omega) w earlier
    have old : c.roster = a.1 := (b.roster a.1 a.2 d k).symm.trans atK
    let y := g.advance k a
    have eq : b.slice y.1 y.2 d k = c :=
      congrArg Segment.record (g.advanceHistory cert k hk a atK (safe k (by omega)) k le_rfl)
    have now : y.1 = match c.req with
        | none => c.roster
        | some i => insert i c.roster :=
      (b.roster a.1 a.2 d (k+1)).trans (b.later a.1 a.2 d k).2
    have changed : y.2 = b.shift a.1 y.1 c.stage a.2 := rfl
    change _ = b.resume true (b.slice y.1 y.2 d (k+1)) y.2
    rw [ih (by omega) earlier,slice,eq,more]
    change b.resume true c a.2 = _
    unfold Cursor.req at now
    cases e : c.rest with
    | endOf =>
      simp only [resume,e]
    | next i f =>
      rw [e] at now
      change y.1 = insert i c.roster at now
      conv => lhs; unfold resume; rw [e]
      rw [← old,now] at changed
      rw [now,changed]
      exact b.forward _ f true _ _

variable [Fintype Ω]

theorem secure {lam N s B c : ℕ}
    (ch : b.Change d bad edge) (rate : ∀ T, 2^s * (bad T).card ≤ Fintype.card Ω)
    (small : 2^B * edge.card ≤ 2^13 * (N+s)^2 * (n+2) * Fintype.card Ω)
    (ht : t ≤ n) (hn : 2 ≤ n) (hc : N+2 ≤ 2^c)
    (hs : lam + 2*n + 2*c + 40 ≤ s) (hB : 2*s+2*n ≤ B) :
    System.TV lam (fun w => d.run (b.step true) (b.start w))
      (fun w => d.run (b.step false) (b.start w)) := by
  classical
  let g := b.system d bad edge
  let tr : SetOf n → Fin (0+10) → Trial Ω s := fun T _ => ⟨bad T,rate T⟩
  have cover (T) : g.faults T ⊆ exceptional (tr T) :=
    fun _ h => mem_biUnion.mpr ⟨0,mem_univ _,h⟩
  have cert := b.localChange d bad edge ch
  intro test inst
  let badAll := g.charge t g.faults ∪ g.charge t (fun _ => g.edge)
  have budget := adaptiveBudgetHalf hn (Nat.zero_le N) hc hs (by omega : 2*s ≤ B-2*n)
    (System.faultsBound cert ht tr cover) (System.edgeBound cert ht (by omega) small)
  have good (w : Ω) (hw : w ∈ badAllᶜ) : g.safe w (t+1) :=
    g.clean (fun h => mem_compl.mp hw (mem_union_left _ h))
      (fun h => mem_compl.mp hw (mem_union_right _ h))
  have same (w : Ω) (hw : w ∈ badAllᶜ) :
      d.run (b.step true) (b.start w) = d.run (b.step false) (b.start (g.complete t w)) := by
    let a := g.pos w t
    have eq : b.slice univ (g.complete t w) d t = b.slice a.1 a.2 d t :=
      congrArg Segment.record (g.matchRun cert w (good w hw) t le_rfl)
    apply Option.some.inj
    rw [b.simulated w d bad edge ch t le_rfl (fun j hj => good w hw j (by omega)),
      b.actual _ d t,← b.lastSlice _ _ _ true,← b.lastSlice _ _ _ false,eq]
  have sc := tapeComparison badAllᶜ (fun w => d.run (b.step true) (b.start w))
    (fun w => d.run (b.step false) (b.start w)) (g.complete t) (g.decode t)
    (fun w hw => g.recover cert w (good w hw)) (fun w hw => (same w hw).symm) test
  have hc' : (badAllᶜ).card + badAll.card = Fintype.card Ω := by
    rw [card_compl,Nat.sub_add_cancel (card_le_univ _)]
  apply le_trans _ budget
  apply Nat.mul_le_mul (Nat.pow_le_pow_right (by decide : 0 < 2) (Nat.le_succ lam))
  apply le_trans _ (show badAll.card ≤ _ from card_union_le _ _)
  dsimp only at sc ⊢
  omega

end CRTActive.Interaction.Kernel
