import Std

/- A cut in an accepting path yields a left and a right contribution.
   The hypotheses about the protocol supplying this cut are external. -/
namespace Cut
def parity : List Bool → Bool
  | [] => false
  | a :: l => a ^^ parity l

theorem pairIdentity : ∀ a b c d e f : Bool,
    ((a ^^ b) && (c ^^ d) && (e ^^ f)) =
     ((((a && c) ^^ (b && d)) && (e ^^ f)) ^^
      (((a && e) ^^ (b && f)) && (c ^^ d)) ^^
      (((c && e) ^^ (d && f)) && (a ^^ b))) := by decide

theorem share : ∀ w pad v : Bool, ((pad && v) ^^ ((pad ^^ w) && v)) = (w && v) :=
  by decide

private theorem reassoc : ∀ a b c : Bool, ((a ^^ b) ^^ c) = (a ^^ (b ^^ c)) := by decide
private theorem dl : ∀ a b c : Bool, (a && (b ^^ c)) = ((a && b) ^^ (a && c)) := by decide
private theorem dr : ∀ a b c : Bool, ((a ^^ b) && c) = ((a && c) ^^ (b && c)) := by decide

theorem appendParity (xs ys : List Bool) :
    parity (xs ++ ys) = (parity xs ^^ parity ys) := by
  induction xs with
  | nil => simp [parity]
  | cons a xs ih => simp only [List.cons_append, parity, ih, reassoc]

theorem scale (a : Bool) (xs : List Bool) :
    parity (xs.map (fun x => a && x)) = (a && parity xs) := by
  induction xs with
  | nil => simp [parity]
  | cons x xs ih => simp only [List.map_cons, parity, ih, dl]

def joinPaths (xs ys : List Bool) :=
  xs.flatMap fun x => ys.map fun y => x && y

theorem rectangle (xs ys : List Bool) :
    parity (joinPaths xs ys) = (parity xs && parity ys) := by
  unfold joinPaths
  induction xs with
  | nil => simp [parity]
  | cons x xs ih => rw [List.flatMap_cons, appendParity, ih, scale, parity, dr]

variable {S K : Type}
def dot (states : List S) (l r : S → Bool) :=
  parity (states.map fun s => l s && r s)

theorem handoff (states : List S) (pref suff : S → List Bool) :
    parity (states.flatMap fun s => joinPaths (pref s) (suff s)) =
    dot states (fun s => parity (pref s)) (fun s => parity (suff s)) := by
  unfold dot
  induction states with
  | nil => rfl
  | cons x xs ih => rw [List.flatMap_cons, appendParity, ih, rectangle, List.map_cons, parity]

theorem concatenate (keys : List K) (states : K → List S) (l r : K → S → Bool) :
    parity (keys.map fun k => dot (states k) (l k) (r k)) =
    dot (keys.flatMap fun k => (states k).map (fun s => (k,s)))
      (fun p => l p.1 p.2) (fun p => r p.1 p.2) := by
  unfold dot
  induction keys with
  | nil => rfl
  | cons k ks ih =>
    rw [List.map_cons, parity, ih, List.flatMap_cons, List.map_append,
        appendParity, List.map_map]
    rfl
private theorem shuffle : ∀ a b c d : Bool,
    ((a ^^ b) ^^ (c ^^ d)) = ((a ^^ c) ^^ (b ^^ d)) := by decide

private theorem dotAdd (states : List S) (f g r : S → Bool) :
    dot states (fun s => f s ^^ g s) r = (dot states f r ^^ dot states g r) := by
  unfold dot
  induction states with
  | nil => rfl
  | cons x xs ih => rw [List.map_cons, parity, ih, List.map_cons, List.map_cons, parity, parity, dr, shuffle]

private theorem dotZero (states : List S) (r : S → Bool) :
    dot states (fun _ => false) r = false := by
  unfold dot
  induction states with
  | nil => rfl
  | cons x xs ih => rw [List.map_cons, parity, ih]; rfl

variable [DecidableEq S]

private theorem oneState (states : List S) (t : S) (v : Bool) (r : S → Bool)
    (hs : states.Nodup) :
    dot states (fun s => if t = s then v else false) r =
    (if t ∈ states then v && r t else false) := by
  unfold dot
  induction states with
  | nil => simp [parity]
  | cons x xs ih =>
    obtain ⟨hx, hn⟩ := List.nodup_cons.mp hs
    rw [List.map_cons, parity, ih hn]
    by_cases ht : t = x
    · subst t; simp [hx]
    · simp [ht]

def routing (arrivals : List (S × Bool)) (s : S) :=
  parity (arrivals.map fun a => if a.1 = s then a.2 else false)

/-- A generator may visit the same boundary state many times and in any
    order. Each continuation sees just the state and its own input. -/
theorem stream (states : List S) (arrivals : List (S × Bool)) (tailPaths : S → List Bool)
    (hs : states.Nodup) (hc : ∀ a ∈ arrivals, a.1 ∈ states) :
    parity (arrivals.flatMap fun a => (tailPaths a.1).map (fun v => a.2 && v)) =
    dot states (routing arrivals) (fun s => parity (tailPaths s)) := by
  induction arrivals with
  | nil => exact (dotZero states _).symm
  | cons a l ih =>
    have ha : a.1 ∈ states := hc a (by simp)
    have h : ∀ z ∈ l, z.1 ∈ states := by
      intro z hz
      exact hc z (List.mem_cons_of_mem a hz)
    have hr : routing (a::l) =
        (fun s => (if a.1 = s then a.2 else false) ^^ routing l s) := rfl
    rw [List.flatMap_cons, appendParity, scale, ih h, hr, dotAdd, oneState _ _ _ _ hs]
    simp [ha]


/-- A checkpoint label fixes a sequence of segments. Each segment may
    have arbitrarily many path weights and reads just one varying input. -/
abbrev Segment (I J : Type) := Sum (I → List Bool) (J → List Bool)
variable {I J : Type}

def paths (i : I) (j : J) : List (Segment I J) → List Bool
  | [] => [true]
  | .inl a :: rest => joinPaths (a i) (paths i j rest)
  | .inr b :: rest => joinPaths (b j) (paths i j rest)

def leftPart (i : I) : List (Segment I J) → Bool
  | [] => true
  | .inl a :: rest => parity (a i) && leftPart i rest
  | .inr _ :: rest => leftPart i rest

def rightPart (j : J) : List (Segment I J) → Bool
  | [] => true
  | .inl _ :: rest => rightPart j rest
  | .inr b :: rest => parity (b j) && rightPart j rest

private theorem regroup : ∀ a b c : Bool, (a && (b && c)) = ((a && b) && c) := by decide
private theorem exchange : ∀ a b c : Bool, (a && (b && c)) = (b && (a && c)) := by decide

theorem separated (i : I) (j : J) (segments : List (Segment I J)) :
    parity (paths i j segments) = (leftPart i segments && rightPart j segments) := by
  induction segments with
  | nil => rfl
  | cons step rest ih =>
    cases step with
    | inl a => rw [paths, rectangle, ih, leftPart, rightPart, regroup]
    | inr b => rw [paths, rectangle, ih, leftPart, rightPart, exchange (parity (b j))]

theorem checkpoints (i : I) (j : J) (keys : List K) (segments : K → List (Segment I J)) :
    parity (keys.flatMap fun k => paths i j (segments k)) =
    dot keys (fun k => leftPart i (segments k)) (fun k => rightPart j (segments k)) := by
  unfold dot
  induction keys with
  | nil => rfl
  | cons k ks ih => rw [List.flatMap_cons, appendParity, ih, separated, List.map_cons, parity]


end Cut

#print axioms Cut.pairIdentity
#print axioms Cut.share
#print axioms Cut.handoff
#print axioms Cut.concatenate
#print axioms Cut.stream

#print axioms Cut.checkpoints
