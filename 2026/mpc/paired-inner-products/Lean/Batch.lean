import Simulator

/-! A bundled transfer between two endpoints. False indexes the choice holder.
    Index I may include a block number. All blocks use one common offset.
    The return message is the XOR of the two ciphertexts. Together with the
    chosen bit and chosen hash this determines both ciphertexts. -/
noncomputable section
namespace VariablePacking.Batch
open Classical Adaptive

abbrev Key (J : Type) := J → B
abbrev Streams (I W : Type) := I → (W → B) → B
abbrev Tag (N A : Type) := Sum N (A × B)
abbrev Answer (I J W : Type) := Sum ((B → Key J) × Streams I W) B

structure Input (A : Type) where
  u : A → B
  v : A → B
  received : A → B

structure Coins (I A J W N : Type) where
  offset : Key J
  seed : N → Key J
  bits : Streams I W
  hash : A → B → B


abbrev View (I A J W N : Type) :=
  Sum (((A → B) × (A → B)) × (N → Key J) × Streams I W × (A → B) × (A → B))
    ((A → B) × Key J × (N → Key J) × Streams I W × (A → B → B))

variable {I A J W N : Type} [Fintype I] [Fintype A] [Fintype J] [Fintype W]
  [DecidableEq W] [DecidableEq A] [DecidableEq J]
  (D : Frame I A J W)

/-- Children of a node outside the missing path are outside it.
    Every stream bit assigned to a visible leaf is outside its puncture. -/
structure Forest (D : Frame I A J W) (N : Type) where
  path : Key J → N → Prop
  child : N → B → Option N
  leaf : I → (W → B) → N
  below : ∀ x n c m, ¬path x n → child n c = some m → ¬path x m
  missing : ∀ x i, path x (leaf i (mat (D.p i) x))

variable (f : Forest D N)
  (bg : Tag N A → Key J → Answer I J W)
local notation "Tape" => Coins I A J W N

instance [Fintype N] : Fintype Tape :=
  Fintype.ofInjective (fun w : Tape => (w.offset,w.seed,w.bits,w.hash)) (by
    rintro ⟨_,_,_,_⟩ ⟨_,_,_,_⟩ h
    simpa using h)

def children (w : Tape) (n : N) : B → Key J :=
  fun c => (f.child n c).elim 0 w.seed

def outputs (w : Tape) (n : N) : Streams I W :=
  fun i y => if f.leaf i y = n then w.bits i y else 0

def cell (x : Input A) (w : Tape) : Tag N A → Key J × Answer I J W
  | .inl n => (w.seed n,.inl (children D f w n, outputs D f w n))
  | .inr (a,c) =>
    (fun j => D.table w.bits a j + (x.u a + c) * w.offset j, .inr (w.hash a c))

def protectedCell (x : Input A) (w : Tape) (s : Set Bool) : Tag N A → Prop
  | .inl n => false ∉ s ∧ (true ∉ s ∨ f.path w.offset n)
  | .inr (a,c) => true ∉ s ∧ (false ∉ s ∨ c ≠ x.u a)

def expose (x : Input A) (w : Tape) : Bool → View I A J W N
  | false => .inl ((x.u,x.received),w.seed,w.bits,fun a => w.hash a (x.u a),
      fun a => x.v a + w.hash a 0 + w.hash a 1)
  | true => .inr (x.v,w.offset,fun n => if f.path w.offset n then 0 else w.seed n,
      D.fill x.u w.offset w.bits,w.hash)

def game : Game Bool (View I A J W N) (Tag N A) (Answer I J W) J Tape (Input A) :=
  ⟨expose D f,cell D f,protectedCell D f,bg⟩

def allowed (s : Set Bool) (x y : Input A) : Prop :=
  (false ∈ s → x.u = y.u ∧ x.received = y.received) ∧ (true ∈ s → x.v = y.v)

theorem eq_known (valid : D.Valid) {x y : Input A} {w z : Tape} {s : Set Bool}
    (same : ∀ e ∈ s, expose D f x w e = expose D f y z e) :
    (game D f bg).Agree x w y z s := by
  refine ⟨same,?_⟩
  intro u hu t k
  have ha (h : false ∈ u) := same false (hu h)
  have hb (h : true ∈ u) := same true (hu h)
  simp only [expose,Sum.inl.injEq,Sum.inr.injEq,Prod.mk.injEq] at ha hb
  have hp : protectedCell D f x w u t ↔ protectedCell D f y z u t := by
    cases t with
    | inl n =>
      by_cases h : true ∈ u
      · simp only [protectedCell,(hb h).2.1]
      simp [protectedCell,h]
    | inr p =>
      by_cases h : false ∈ u
      · simp only [protectedCell,(ha h).1.1]
      simp [protectedCell,h]
  suffices he : ¬protectedCell D f x w u t → cell D f x w t = cell D f y z t by
    by_cases h : protectedCell D f x w u t
    · simp [Game.reply,game,h,hp.mp h]
    simp [Game.reply,game,he h,h,hp.not.mp h]
  intro h
  cases t with
  | inl n =>
    by_cases a : false ∈ u
    · simp only [cell]
      unfold children outputs
      simp only [(ha a).2.1,(ha a).2.2.1]
    have b : true ∈ u := by by_contra b; exact h ⟨a,.inl b⟩
    have hn : ¬f.path w.offset n := fun e => h ⟨a,.inr e⟩
    have re (m : N) (hm : ¬f.path w.offset m) : w.seed m = z.seed m := by
      have e := congrFun (hb b).2.2.1 m
      simpa [← (hb b).2.1,hm] using e
    have ec : children D f w n = children D f z n := by
      funext c
      unfold children
      cases hc : f.child n c with
      | none => rfl
      | some m => exact re m (f.below _ _ _ _ hn hc)
    have eo : outputs D f w n = outputs D f z n := by
      funext i j
      by_cases e : f.leaf i j = n
      · have diff : j ≠ mat (D.p i) w.offset := by
          rintro rfl
          exact hn (e ▸ f.missing w.offset i)
        have eq := congrFun (congrFun (hb b).2.2.2.1 i) j
        simp [Frame.fill,complete,← (hb b).2.1,diff] at eq
        simp [outputs,e,eq]
      simp [outputs,e]
    simp only [cell,re n hn,ec,eo]
  | inr p =>
    obtain ⟨a,c⟩ := p
    by_cases b : true ∈ u
    · have he : ∀ j, D.table w.bits a j + (x.u a + c) * w.offset j =
          D.table z.bits a j + (y.u a + c) * z.offset j := by
        intro j
        rw [add_mul,add_mul,← add_assoc,← add_assoc,← D.correlation valid,
          ← D.correlation valid,(hb b).2.2.2.1,(hb b).2.1]
      simp only [cell,funext he,(hb b).2.2.2.2]
    have aa : false ∈ u := by by_contra aa; exact h ⟨b,.inl aa⟩
    have sel : c = x.u a := by by_contra he; exact h ⟨b,.inr he⟩
    have eh := congrFun (ha aa).2.2.2.1 a
    subst c
    rw [(ha aa).1.1] at eh
    simp only [cell,eh,(ha aa).1.1,(ha aa).2.2.1,badd,zero_mul,add_zero]



def shift (s : Set Bool) (tag : Tag N A) (d : Key J) (w : Tape) : Tape :=
  match tag with
  | .inl n => {w with seed := fun m => if m = n then w.seed m + d else w.seed m}
  | .inr (a,_) => if false ∈ s then {w with offset := w.offset + d}
    else {w with bits := D.fill (δ a) d w.bits}

theorem edits (valid : D.Valid) : (game D f bg).Edits (fun _ => shift D) := by
  intro x s tag d w h
  change protectedCell D f x w s tag at h
  change _ ∧ (cell D f x (shift D s tag d w) tag).1 = (cell D f x w tag).1 + d ∧
    shift D s tag d (shift D s tag d w) = w
  cases tag with
  | inl n =>
    refine ⟨eq_known D f bg valid ?_,by simp [shift,cell],?_⟩
    · intro e he
      cases e with
      | false => exact (h.1 he).elim
      | true =>
        have hn := h.2.resolve_left (not_not.mpr he)
        simp only [expose,shift]
        congr 4
        funext m
        by_cases hm : m = n
        · subst m
          simp [hn]
        simp [hm]
    simp only [shift]
    congr 1
    funext m j
    split <;> simp [bcancel']
  | inr p =>
    obtain ⟨a,c⟩ := p
    by_cases e : false ∈ s
    · have h1 : x.u a + c = 1 := by
        have hc := h.2.resolve_left (not_not.mpr e)
        rcases bcases (x.u a) with h'|h' <;> rcases bcases c with h''|h'' <;>
          simp_all
      refine ⟨eq_known D f bg valid ?_,?_,?_⟩
      · intro j hj
        cases j
        · simp [expose,shift,e]
        exact (h.1 hj).elim
      · funext j
        simp [cell,shift,e,h1,add_assoc]
      simp only [shift,e,↓reduceIte]
      congr 1
      funext j
      simp [bcancel']
    refine ⟨eq_known D f bg valid ?_,?_,?_⟩
    · intro j hj
      cases j
      · exact (e hj).elim
      exact (h.1 hj).elim
    · funext j
      simp [shift,e,cell,D.correlation valid,δ,add_right_comm]
    simp only [shift,e,↓reduceIte,D.fill_involutive _ _ w.bits]

def alter (x y : Input A) (w : Tape) : Tape :=
  {w with hash := fun a c => if c = x.u a then w.hash a c
    else w.hash a c + (x.v a + y.v a)}

omit [Fintype I] [Fintype A] [Fintype J] [Fintype W] [DecidableEq W] [DecidableEq A] [DecidableEq J] in
theorem alter_twice (x y : Input A) : Function.Involutive (alter (I := I) (J := J)
    (W := W) (N := N) x y) := by
  intro w
  simp only [alter]
  congr 1
  funext a c
  split <;> simp [bcancel']

omit [Fintype I] [Fintype A] [Fintype J] [Fintype W] [DecidableEq W] [DecidableEq A] [DecidableEq J] in
theorem preserve_return (x y : Input A) (w : Tape) (a : A) :
    x.v a + w.hash a 0 + w.hash a 1 =
      y.v a + (alter x y w).hash a 0 + (alter x y w).hash a 1 := by
  have he (v v' r t : B) : v' + r + (t + (v + v')) = v + r + t := by
    calc
      _ = v + r + t + (v' + v') := by ring
      _ = _ := by simp [badd]
  rcases bcases (x.u a) with h|h
  · simp [alter,h,he]
  simp only [alter,h,zero_ne_one,↓reduceIte]
  rw [add_right_comm (y.v a), he,add_right_comm]

omit [Fintype I] [DecidableEq A] [DecidableEq J] in
theorem completed (x y : Input A) (w : Tape) :
    D.fill y.u w.offset (D.fill (x.u + y.u) w.offset w.bits) =
      D.fill x.u w.offset w.bits := by
  funext i v
  have hm : mat D.g (x.u + y.u) i = mat D.g x.u i + mat D.g y.u i := by
    simp [mat,mul_add,Finset.sum_add_distrib]
  have hf (u : A → B) (z : Streams I W) :
      D.fill u w.offset z i v = z i v + δ v (mat (D.p i) w.offset) * mat D.g u i :=
    complete_parity (z i) (mat (D.p i) w.offset) (mat D.g u i) v
  rw [hf,hf,hf,hm,mul_add,← add_assoc,bcancel']

theorem private_batch (valid : D.Valid) : (game D f bg).Private allowed := by
  intro s x y h
  by_cases ha : false ∈ s
  · obtain ⟨hu,hr⟩ := h.1 ha
    by_cases hb : true ∈ s
    · refine ⟨Equiv.refl _,fun w => eq_known D f bg valid ?_⟩
      intro e _
      cases e <;> simp [expose,hu,hr,h.2 hb]
      rfl
    refine ⟨(alter_twice x y).toPerm,fun w => eq_known D f bg valid ?_⟩
    intro e he
    cases e with
    | true => exact (hb he).elim
    | false =>
      change expose D f x w false = expose D f y (alter x y w) false
      simp only [expose,← hu,hr,← preserve_return x y]
      simp [alter]
  let g (w : Tape) := {w with bits := D.fill (x.u + y.u) w.offset w.bits}
  have inv : Function.Involutive g := by
    intro w
    simp only [g,D.fill_involutive _ _ w.bits]
  refine ⟨inv.toPerm,fun w => eq_known D f bg valid ?_⟩
  intro e he
  cases e with
  | false => exact (ha he).elim
  | true =>
    change expose D f x w true = expose D f y (g w) true
    simp only [expose,g,h.2 he,completed D x y w]

end VariablePacking.Batch
#print axioms VariablePacking.Batch.eq_known
#print axioms VariablePacking.Batch.edits
#print axioms VariablePacking.Batch.completed
#print axioms VariablePacking.Batch.preserve_return
#print axioms VariablePacking.Batch.private_batch
