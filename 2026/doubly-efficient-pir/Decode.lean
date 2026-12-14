import Lookup
import Intervals
/-!
An algebraic certificate for a fixed choice of all coins. Expand the inner
block identities and their XOR shares. For each expanded term, assume
equality with its weighted lookups. A concrete application below derives
this equality for one pass of the ordered majority construction with
arbitrary masks and any split that fits. This is an algebraic check.
The size and local availability of tables are proved in the paper.
-/
namespace Decode
open Lookup
variable {L I J B M P : Type}

theorem cat (l r : List L) (v : L → Bool) :
    parity (l ++ r) v = (parity l v ^^ parity r v) := by
  induction l with
  | nil => simp [parity]
  | cons x xs ih =>
    change (v x ^^ parity (xs ++ r) v) = (v x ^^ parity xs v ^^ parity r v)
    rw [ih, Bool.xor_assoc]

theorem flatten (l : List I) (f : I → List L) (v : L → Bool) :
    parity (l.flatMap f) v = parity l (fun i => parity (f i) v) := by
  induction l with
  | nil => rfl
  | cons x xs ih =>
    rw [List.flatMap_cons, cat, ih]
    rfl

theorem reindex (l : List I) (f : I → L) (v : L → Bool) :
    parity (l.map f) v = parity l (fun i => v (f i)) := by
  induction l with
  | nil => rfl
  | cons x xs ih =>
    change (v (f x) ^^ parity (xs.map f) v) = _
    rw [ih]
    rfl

theorem inside (l : List I) (v w : I → Bool) (agree : ∀ i ∈ l, v i = w i) :
    parity l v = parity l w := by
  induction l with
  | nil => rfl
  | cons x xs ih =>
    change (v x ^^ parity xs v) = (w x ^^ parity xs w)
    rw [agree x (by simp), ih (by intro i hi; exact agree i (by simp [hi]))]

/-- Include server number in the answer index M and share owner in P. -/
abbrev Atom (B M P : Type) := B × M × P

def choices (b : B) (ms : List M) (ps : List P) : List (Atom B M P) :=
  ms.flatMap fun m => ps.map fun p => (b,m,p)

def expanded (ms : List M) (ps : List P) : List B → List (List (Atom B M P))
  | [] => [[]]
  | b::bs => (choices b ms ps).flatMap fun a => (expanded ms ps bs).map (a :: ·)

def bit (ans : B → M → I → Bool) (share : B → M → P → Bool) (z : I)
    (a : Atom B M P) := ans a.1 a.2.1 z && share a.1 a.2.1 a.2.2

theorem blocks (bs : List B) (ms : List M) (ps : List P)
    (ans : B → M → I → Bool) (share : B → M → P → Bool) (c : B → M → Bool)
    (shares : ∀ b m, parity ps (share b m) = c b m)
    (z : I) :
    parity (expanded ms ps bs) (fun t => t.all (bit ans share z)) =
      bs.all (fun b => parity ms (fun m => ans b m z && c b m)) := by
  induction bs with
  | nil => rfl
  | cons b bs ih =>
    have step (a : Atom B M P) :
        parity ((expanded ms ps bs).map (a :: ·)) (fun t => t.all (bit ans share z)) =
        (bit ans share z a && bs.all (fun bb => parity ms (fun m => ans bb m z && c bb m))) := by
      rw [reindex]
      simp only [List.all_cons]
      rw [scale (expanded ms ps bs) (bit ans share z a) (fun t => t.all (bit ans share z)), ih]
    have one : parity (choices b ms ps) (bit ans share z) =
        parity ms (fun m => ans b m z && c b m) := by
      rw [choices, flatten]
      apply inside
      intro m _
      rw [reindex]
      change parity ps (fun p => ans b m z && share b m p) = _
      rw [scale _ _ (share b m), shares]
    rw [expanded, flatten]
    simp only [step, List.all_cons]
    generalize bs.all (fun bb => parity ms (fun m => ans bb m z && c bb m)) = v
    rw [← one]
    simp only [Bool.and_comm _ v]
    exact scale _ v (bit ans share z)

variable [DecidableEq I]

theorem decode (bs : List B) (ms : List M) (ps : List P)
    (records : List I) (db : I → Bool) (target : I) (mem : target ∈ records)
    (nd : records.Nodup)
    (ans : B → M → I → Bool) (share : B → M → P → Bool) (c : B → M → Bool)
    (shares : ∀ b m, parity ps (share b m) = c b m)
    (inner : ∀ z, bs.all (fun b => parity ms (fun m => ans b m z && c b m)) = decide (z = target))
    (kernel : L → J → I → Bool) (addr : L → J) (weight : L → Bool)
    (route : List (Atom B M P) → List L)
    (cert : ∀ z, ∀ t ∈ expanded ms ps bs,
        parity (route t) (fun l => weight l && kernel l (addr l) z) = t.all (bit ans share z)) :
    parity ((expanded ms ps bs).flatMap route)
      (fun l => weight l && store records db kernel l (addr l)) = db target := by
  apply retrieve _ _ _ _ _ _ target mem nd
  intro z
  rw [flatten, ← inner z, ← blocks bs ms ps ans share c shares z]
  apply inside
  intro t ht
  exact cert z t ht

abbrev Port (B M P : Type) := Atom B M P × Bool

def ports (t : List (Atom B M P)) := t.flatMap fun a => [(a,false),(a,true)]

def readPort (ans : B → M → I → Bool) (share : B → M → P → Bool) (z : I)
    (a : Port B M P) :=
  if a.2 then share a.1.1 a.1.2.1 a.1.2.2 else ans a.1.1 a.1.2.1 z

omit [DecidableEq I] in
theorem collect (ans : B → M → I → Bool) (share : B → M → P → Bool) (z : I)
    (t : List (Atom B M P)) : (ports t).all (readPort ans share z) = t.all (bit ans share z) := by
  induction t with
  | nil => rfl
  | cons a t ih =>
    change (readPort ans share z (a,false) &&
        (readPort ans share z (a,true) && (ports t).all (readPort ans share z))) = _
    rw [ih, ← Bool.and_assoc]
    rfl

/-- Result of a single ordered separation for one expanded product.
The left and right sides can be calculated as individual contributions.
The old output is written via its low-order coefficients. -/
def firstPass (value : I → Port B M P → Bool) (d h : Nat)
    (pads : I → List (Atom B M P) → Port B M P → Nat → Bool)
    (l : List (Atom B M P) × Bool) (_ : Unit) (z : I) :=
  let src := ((ports l.1).take d).map fun b => (value z b, pads z l.1 b)
  let u := ((ports l.1).drop d).map (value z)
  let f := Intervals.actual src h 0
  if l.2 then f u else Pass.monomials u (Pass.truncate h f)

theorem onePass (bs : List B) (ms : List M) (ps : List P)
    (records : List I) (db : I → Bool) (target : I) (mem : target ∈ records)
    (nd : records.Nodup)
    (ans : B → M → I → Bool) (share : B → M → P → Bool) (c : B → M → Bool)
    (shares : ∀ b m, parity ps (share b m) = c b m)
    (inner : ∀ z, bs.all (fun b => parity ms (fun m => ans b m z && c b m)) = decide (z = target))
    (d h : Nat) (pos : 0 < h)
    (fit : ∀ t ∈ expanded ms ps bs, ((ports t).take d).length + 2*h ≤ ((ports t).drop d).length + 2)
    (pads : I → List (Atom B M P) → Port B M P → Nat → Bool) :
    parity ((expanded ms ps bs).flatMap (fun t => [(t,true), (t,false)]))
        (fun l => store records db (firstPass (readPort ans share) d h pads) l ()) = db target := by
  refine decode bs ms ps records db target mem nd ans share c shares inner
    (firstPass (readPort ans share) d h pads) (fun _ => ()) (fun _ => true)
    (fun t => [(t,true),(t,false)]) ?_
  intro z t ht
  let src := ((ports t).take d).map fun b => (readPort ans share z b, pads z t b)
  let u := ((ports t).drop d).map (readPort ans share z)
  have width : src.length + 2*h ≤ u.length + 2 := by
    simpa only [src, u, List.length_map] using fit t ht
  change (Intervals.actual src h 0 u ^^
      (Pass.monomials u (Pass.truncate h (Intervals.actual src h 0)) ^^ false)) =
      t.all (bit ans share z)
  rw [Bool.xor_false, Intervals.maskedSplit _ _ _ _ pos width]
  have eq := List.all_append (xs := (ports t).take d) (ys := (ports t).drop d) (f := readPort ans share z)
  rw [List.take_append_drop, collect] at eq
  simpa only [src, u, List.all_map, Function.comp_def, id_eq] using eq.symm

#print axioms Decode.decode
#print axioms Decode.onePass
end Decode
