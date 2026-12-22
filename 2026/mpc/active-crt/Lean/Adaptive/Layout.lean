module
public import Adaptive.Circuit

@[expose] public section
noncomputable section
namespace CRTActive.Circuit
open Gates Masks

abbrev Layout (K : Type) := List (Op × K)

def blank : Tape := ⟨0,0,0,0,0,0⟩

variable {K : Type} [DecidableEq K] {p D A B R L : ℤ} {x y : Wires}

def scatter : Layout K → List Tape → K → Tape
| (_,k)::ls, r::rs, j => if j = k then r else scatter ls rs j
| _, _, _ => blank

def load (layout : Layout K) (v : K → Tape) :=
  layout.map fun e => Cell.mk e.1 (v e.2)

theorem scatterNeg (ls : Layout K) (rs : List Tape) (k : K) :
    scatter ls (rs.map Neg.neg) k = -scatter ls rs k := by
  have bz : -blank = blank := by ext <;> exact neg_zero
  induction ls generalizing rs with
  | nil => simp [scatter,bz]
  | cons h t ih =>
    cases rs with
    | nil => simp [scatter,bz]
    | cons r rs =>
      simp only [List.map_cons, scatter, ih]
      split <;> rfl

theorem scatterProp {f : Tape → Prop} (hb : f blank) (ls : Layout K) (rs : List Tape)
    (h : ∀ r ∈ rs, f r) (k : K) : f (scatter ls rs k) := by
  induction ls generalizing rs with
  | nil => exact hb
  | cons a ls ih =>
    cases rs with
    | nil => exact hb
    | cons r rs =>
      rw [scatter]
      split
      · exact h _ List.mem_cons_self
      · exact ih rs fun z hz => h z (List.mem_cons_of_mem _ hz)

theorem scatterValid (cop : IsCoprime p D) (cop' : IsCoprime p B) (nested : D ∣ B)
    (h : agrees D x y) (cs : List Cell) (ha : authenticated p x cs) (ls : Layout K) (k : K) :
    Admissible p D (scatter ls (requests p D D B x y cs) k) := by
  refine scatterProp ?_ ls _ (solvable cop cop' nested h cs ha) k
  exact ⟨dvd_zero _,dvd_zero _,dvd_zero _,dvd_zero _,dvd_zero _,dvd_zero _,
    Int.ModEq.refl _,Int.ModEq.refl _⟩

/-- A row can be assigned to any gate. Reading all updated groups gives
exactly the cells computed by the topological shift. -/
theorem reload {v w : K → Tape} (ls : Layout K)
    (unique : (ls.map Prod.snd).Nodup)
    (h : ∀ k ∈ ls.map Prod.snd,
      w k = v k + scatter ls (requests p D A B x y (load ls v)) k) :
    load ls w = shift p D A B x y (load ls v) := by
  induction ls generalizing x y with
  | nil => rfl
  | cons a ls ih =>
    obtain ⟨o,k⟩ := a
    simp only [List.map_cons,List.nodup_cons] at unique
    simp only [load,List.map_cons,requests,scatter] at h
    have hk := h k List.mem_cons_self
    rw [ite_eq_left rfl] at hk
    rw [show load ((o,k)::ls) w = ⟨o,w k⟩::load ls w from rfl,
      show load ((o,k)::ls) v = ⟨o,v k⟩::load ls v from rfl,shift,hk]
    congr 1
    apply ih unique.2
    intro j hj
    have ne : j ≠ k := by rintro rfl; exact unique.1 hj
    have e := h j (List.mem_cons_of_mem _ hj)
    rw [ite_eq_right ne] at e
    exact e

def close (R L : ℤ) (x y : Wires) := ∀ i, |y i - x i| ≤ R*L

theorem readClose (h : close R L x y) (a : Arg) : |a.read y - a.read x| ≤ 2*R*L := by
  have pos := (abs_nonneg _).trans (h 0)
  rw [mul_assoc,two_mul]
  cases a with
  | literal z => simp only [Arg.read,sub_self,abs_zero]; omega
  | wire i => exact (h i).trans (by omega)
  | plus i j =>
    rw [Arg.read,Arg.read,add_sub_add_comm]
    exact (abs_add_le _ _).trans (add_le_add (h i) (h j))
  | minus i j =>
    rw [Arg.read,Arg.read,sub_sub_sub_comm]
    exact (abs_sub _ _).trans (add_le_add (h i) (h j))

def bounded (R L : ℤ) (x : Wires) : List Cell → Prop
| [] => True
| c::cs => c.op.stage.controlled R L (args c.op x) c.tape ∧ bounded R L (extend c x) cs

theorem costs (h : Scale p D R L) (h' : Scale p B R L) (hc : close R L x y)
    (cs : List Cell) (hb : bounded R L x cs) :
    ∀ r ∈ requests p D D B x y cs, RequestBounds R L r := by
  induction cs generalizing x y with
  | nil => simp [requests]
  | cons c cs ih =>
    rw [bounded] at hb
    have hz : |move p D D B c.op x y| ≤ R*L := by
      unfold move
      cases c.op.release with
      | none => exact h.lift _
      | some r => exact h.terminal h' _ _ _
    have hd : |wire (change p D D B x y c) - wire c| ≤ R*L := by
      by_cases he : c.op.stage = .unused
      · have he' : change p D D B x y c = c := by simp only [change,he,unusedExact]
        rw [he',sub_self,abs_zero]
        exact (abs_nonneg _).trans hz
      · unfold wire change
        simp only [outputExact _ _ _ _ _ _ he,add_sub_cancel_left]
        exact hz
    rw [requests]
    intro r hr
    rcases List.mem_cons.mp hr with e | e
    · subst r
      exact requestBounds h hb.1 (readClose hc c.op.left) (readClose hc c.op.right) hz
    · apply ih _ hb.2 r e
      rintro (_|i)
      · exact hd
      · exact hc i

end CRTActive.Circuit
