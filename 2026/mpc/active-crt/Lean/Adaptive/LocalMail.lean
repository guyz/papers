module
public import Adaptive.Mail
public import Adaptive.Alignment

/-!
# Computing a holder's shares from its retained messages

A receiving party has one column from each dealer, one share per input
and the king's replies in the third position of each group of three
records. The formulas below use the holder's own records, the public
code and the public challenge. No other party's record or reconstructed
integer is an argument to the local arithmetic.
-/

@[expose] public section
noncomputable section
namespace CRTActive.Hybrid.Wire.Residues
open Finset Protocol Network Signals
open Concrete (roster)
open Alignment (view raw Legal Margins)
open scoped Classical

variable {γ : Type} {d : Sizes Empty} {t s : ℕ} (c : Spec γ d t s)
  (x : Circuit.Wires) (w : Coins γ d s)
  {r u : Roster d} {h : Clock γ d t} {i : Fin d.n} {l : Log γ d}

/-- The state that would be disclosed to the party itself.
The choice of the roster containing the party does not affect it. -/
def personal (i : Fin d.n) : Exposed γ :=
  ⟨fun k => Distribution.rawCoins ((deck w).gate k) i.val,
   fun j => if c.owner j = i then some (c.partialInput x univ j,(deck w).input j) else none,
   fun k j a => Slots.point (Gates.distributions c.pub.p ((deck w).gate k) j) a %
     (c.pub.q i.val : ℤ),
   fun j => (c.partialInput x univ j + c.pub.p*(deck w).input j) % (c.pub.q i.val : ℤ)⟩

theorem personalAt (now : i ∈ r) :
    c.disclosedAt x univ (deck w) r i = some (personal c x w i) := by
  rw [Spec.disclosedAt,ite_eq_left now]
  rfl

def files (l : Log γ d) (i : Fin d.n) : Exposed γ :=
  protect c {maskLog := l.mask, inputLog := l.input} i (personal c x w i)

theorem atDisclosure (b : Book γ d t s) {e : Exposed γ}
    (read : c.disclosedAt x univ (deck w) r i = some e) :
    protect c b i e = files c x w (record b) i := by
  have eq : e = personal c x w i := by
    unfold Spec.disclosedAt at read
    split at read
    · exact (Option.some.inj read).symm
    · contradiction
  rw [eq]
  rfl

def dealer (e : Exposed γ) (k : K γ d t) : Gates.Tape :=
  let v := fun j => Masks.moment (range d.n) (fun z => e.columns k.1 z j) k.2.val
  ⟨v 0,v 1,v 2,v 3,v 4,v 5⟩

def input (d : Sizes Empty) (e : Exposed γ) : Circuit.Wires :=
  fun a => if a < d.inputs then e.slots a else 0

def maskOK (l : Log γ d) (i : Fin d.n) (m : Deal γ) : Prop :=
  ∀ k : K γ d t, Adapter.SameTape (c.pub.q i.val)
    (dealer (files c x w l i) k) (c.masks m (deck w) k)

def inputOK (l : Log γ d) (i : Fin d.n) (a : Batch γ d t) : Prop :=
  Circuit.agrees (c.pub.q i.val) (input d (files c x w l i)) (c.inputs x univ a (deck w))

theorem enrolled (live : i ∉ r) : i.val ∈ (snapshot r).honest :=
  mem_sdiff.mpr ⟨mem_range.mpr i.isLt,fun e => live (Concrete.mem_roster.mp e)⟩

theorem maskRows (old : Roster d) (sub : old ⊆ r) (p : Payload γ) (live : i ∉ r)
    (sent : l.mask = some (old,some p.masks)) (h : Clock γ d t) :
    maskOK c x w l i (Adapter.deal c (pack c old r (view c x w r h) p)) := by
  let P := pack c old r (view c x w r h) p
  intro k j
  have atPoint : Slots.point (dealer (files c x w l i) k) j =
      Masks.moment (range d.n) (fun z => (files c x w l i).columns k.1 z j) k.2.val := by
    fin_cases j <;> rfl
  rw [atPoint,Adapter.maskAt c P (enrolled live)]
  simp only [Masks.moment,Int.cast_sum,Int.cast_mul]
  apply Finset.sum_congr rfl
  intro a ha
  let b : Book γ d t s := {maskLog := l.mask,inputLog := l.input}
  have logged := heldColumn c (b := b) old r sub p sent (view c x w r h) rfl
    (personalAt c x w (mem_univ i)) k.1 ⟨a,mem_range.mp ha⟩ j
  unfold files
  rw [logged,Adapter.remCast]

theorem inputRows (old : Roster d) (sub : old ⊆ r) (p : Payload γ) (live : i ∉ r)
    (sent : l.input = some (old,some p.shares)) (past : r ⊆ u) (m : Deal γ)
    (aux : Row (K γ d t)) :
    let P := pack c old r (view c x w r (.aux m)) p
    inputOK c x w l i ⟨m,u,Adapter.replacement c P (view c x w u (.aux m)),fun _ => 0,aux⟩ := by
  intro P
  let dummy : Adapter.Replies γ d t := fun _ => ⟨snapshot r,i,fun _ => 0,false⟩
  have later : P.inputs.corrupt ⊆ roster u := by
    change (snapshot r).corrupt ⊆ roster u
    rw [locked]
    exact Concrete.roster_mono past
  have wire := Adapter.inputSame c (x := x) (T := univ) (w := w) (clock := .aux m)
    P later dummy dummy (enrolled live)
  intro j
  refine Int.ModEq.trans ?_ (wire j)
  apply (ZMod.intCast_eq_intCast_iff _ _ (c.pub.q i.val)).mp
  unfold input Adapter.localInput
  split
  · let b : Book γ d t s := {maskLog := l.mask,inputLog := l.input}
    have held := heldInput c (b := b) old r sub p sent (view c x w r (.aux m)) rfl
      (personalAt c x w (mem_univ i)) j
    unfold files
    rw [held,Adapter.remCast]
  · rfl

/-! ## Locating the reply rows in each holder's inbox -/

def unpack : List (List ℤ) → List ℤ
  | _::_::zs::rest => zs ++ unpack rest
  | _ => []

def answers (l : List (Inbox d)) (i : Fin d.n) := unpack (l.map fun f => f i)

inductive Complete {d : Sizes Empty} : List (Inbox d) → Prop
  | nil : Complete []
  | cons (a b c : Inbox d) {l : List (Inbox d)} (rest : Complete l) :
    Complete (a::b::c::l)

theorem Complete.more {ms : List (Inbox d)} (old : Complete ms) (a b c : Inbox d) :
    Complete (ms ++ [a,b,c]) := by
  induction old with
  | nil => exact .cons _ _ _ .nil
  | cons _ _ _ _ ih => exact .cons _ _ _ ih

theorem completeRows {ms : List (Inbox d)} (old : Complete ms) (a b c : Inbox d) :
    answers (ms ++ [a,b,c]) i = answers ms i ++ c i := by
  induction old with
  | nil => simp [answers,unpack]
  | cons x y z _ ih =>
    change z i ++ _ = (z i ++ _) ++ _
    rw [List.append_assoc]
    exact congrArg (z i ++ ·) ih

def block {J : Type} (os : Code J) (z : Row J) := (os.map Instruction.key).map z

def line (mail : List ℤ) (off : ℕ) (os : Code (K γ d t)) : Row (K γ d t) :=
  fun k => Adapter.readAt mail (off + (ids os).idxOf k)

def prefixRows (a : Batch γ d t) (os : Code (K γ d t)) :=
  block c.code a.c ++ block os a.z

def lastRows (a : Batch γ d t) (de : Diff (K γ d t)) :=
  prefixRows c a c.code ++
    (block c.code (fun k => (de k).1) ++ block c.code (fun k => (de k).2))

def stores (l : Log γ d) (i : Fin d.n) (values : List ℤ) :=
  Complete l.mail ∧
    Adapter.image (c.pub.q i.val) (answers l.mail i) = Adapter.image (c.pub.q i.val) values

theorem inBlock {q : ℕ} {mail left right : List ℤ} {os : Code (K γ d t)}
    {z : Row (K γ d t)} {off : ℕ}
    (eq : Adapter.image q mail = Adapter.image q (left ++ (block os z ++ right)))
    (offset : off = left.length) (o : Instruction (K γ d t)) (ho : o ∈ os) :
    (line mail off os o.key : ZMod q) = (z o.key : ZMod q) := by
  have key : o.key ∈ ids os := List.mem_map.mpr ⟨o,ho,rfl⟩
  have bound : (ids os).idxOf o.key < (block os z).length := by
    rw [block,List.length_map]
    exact List.idxOf_lt_length_of_mem key
  rw [line,Adapter.readImage eq,offset]
  unfold Adapter.readAt
  rw [List.getElem?_append_right (by omega),Nat.add_sub_cancel_left,
    List.getElem?_append_left bound]
  change ((((ids os).map z)[(ids os).idxOf o.key]?).getD 0 : ZMod q) = _
  rw [List.getElem?_map,List.getElem?_idxOf key]
  rfl


theorem replyAt {n : ℕ} (king : Fin d.n) (ms : Frames) (live : i ∉ r)
    (os : Code (K γ d t)) (off : ℕ) (nd : (ids os).Nodup)
    (size : off+os.length ≤ n) (j : ℕ) (hj : j < os.length) :
    (Adapter.readAt (fromKing c n ms i) (off+j) : ZMod (c.pub.q i.val)) =
      (Adapter.readAt (block os (Adapter.row c (replies r king ms os off) os)) j :
        ZMod (c.pub.q i.val)) := by
  have limit : j < (ids os).length := by simp [ids,hj]
  let k := (ids os)[j]
  let M := replies r king ms os off
  have present : k ∈ ids os := List.getElem_mem limit
  have idx : (ids os).idxOf k = j := nd.idxOf_getElem _ limit
  have h : (ms (off+j) i.val : ZMod (c.pub.q i.val)) =
      (Adapter.readReply c (M k) : ZMod (c.pub.q i.val)) := by
    have same := Adapter.sameReply c (m := M k) (enrolled live)
    change (ms (off+(ids os).idxOf k) i.val : ZMod (c.pub.q i.val)) = _ at same
    rw [idx] at same
    exact same
  have pos : off+j < n := by omega
  rw [receivedReply c ms i ⟨off+j,pos⟩,Adapter.remCast,h]
  change _ = (Adapter.readAt ((ids os).map (Adapter.row c M os)) j : ZMod (c.pub.q i.val))
  rw [Adapter.readAt,List.getElem?_map,List.getElem?_eq_getElem limit]
  change _ = (Adapter.row c M os k : ZMod (c.pub.q i.val))
  unfold ids at present
  rw [Adapter.row,ite_eq_left present]

theorem byIndex {xs ys : List ℤ} {q n : ℕ} (lx : xs.length = n) (ly : ys.length = n)
    (agree : ∀ j < n, (Adapter.readAt xs j : ZMod q) = (Adapter.readAt ys j : ZMod q)) :
    Adapter.image q xs = Adapter.image q ys := by
  apply List.ext_getElem (by simp [Adapter.image,lx,ly])
  intro j h₁ _
  have lt : j < n := by simpa [Adapter.image,lx] using h₁
  simpa [Adapter.image,Adapter.readAt,lt.trans_eq lx.symm,lt.trans_eq ly.symm] using agree j lt

theorem oneBlock (king : Fin d.n) (ms : Frames) (live : i ∉ r)
    (os : Code (K γ d t)) (nd : (ids os).Nodup) :
    Adapter.image (c.pub.q i.val) (fromKing c os.length ms i) =
      Adapter.image (c.pub.q i.val) (block os (Adapter.row c (replies r king ms os) os)) := by
  refine byIndex (n := os.length) (by simp [fromKing,coords]) (by simp [block]) ?_
  simpa only [zero_add] using replyAt c (n := os.length) king ms live os 0 nd (by simp)

theorem twoBlocks (king : Fin d.n) (ms : Frames) (live : i ∉ r) :
    Adapter.image (c.pub.q i.val) (fromKing c (2*c.code.length) ms i) =
      Adapter.image (c.pub.q i.val)
        (block c.code (Adapter.row c (replies r king ms c.code) c.code) ++
         block c.code (Adapter.row c (replies r king ms c.code c.code.length) c.code)) := by
  refine byIndex (n := 2*c.code.length) (by simp [fromKing,coords]) (by simp [block,two_mul]) ?_
  intro j hj
  have len (z : Row (K γ d t)) : (block c.code z).length = c.code.length := by simp [block]
  by_cases lt : j < c.code.length
  · have eq := replyAt c (n := 2*c.code.length) king ms live c.code 0 c.unique
      (by omega) j lt
    rw [zero_add] at eq
    unfold Adapter.readAt
    rw [List.getElem?_append_left (by rw [len]; exact lt)]
    exact eq
  · have eq := replyAt c (n := 2*c.code.length) king ms live c.code c.code.length
      c.unique (by omega) (j-c.code.length) (by omega)
    rw [Nat.add_sub_of_le (not_lt.mp lt)] at eq
    unfold Adapter.readAt
    rw [List.getElem?_append_right (by rw [len]; omega),len]
    exact eq

theorem addReply {hist : List (Inbox d)} {before delta : List ℤ}
    {a b z : Inbox d} (log : l.mail = (hist ++ [a]) ++ [b,z])
    (prior : stores c {l with mail := hist} i before)
    (fresh : Adapter.image (c.pub.q i.val) (z i) = Adapter.image (c.pub.q i.val) delta) :
    stores c l i (before ++ delta) := by
  obtain ⟨complete,eq⟩ := prior
  change Complete hist at complete
  change Adapter.image _ (answers hist i) = _ at eq
  unfold stores
  rw [log,List.append_assoc]
  refine ⟨complete.more _ _ _,?_⟩
  change Adapter.image _ (answers (hist ++ [a,b,z]) i) = _
  rw [completeRows complete]
  simp only [Adapter.image,List.map_append] at eq fresh ⊢
  rw [eq,fresh]

theorem extended (a : Batch γ d t) (m : Adapter.Replies γ d t) {j k : ℕ}
    (le : j ≤ k) :
    let os := (c.code.take k).drop j
    prefixRows c a (c.code.take j) ++ block os (Adapter.row c m os) =
      prefixRows c {a with z := Adapter.merge c a.z os m} (c.code.take k) := by
  intro os
  have split : c.code.take j ++ os = c.code.take k := by
    simpa only [List.take_take,min_eq_left le] using List.take_append_drop j (c.code.take k)
  have prior := Adapter.mergePrior c a m le
  have eq₁ : block (c.code.take j) a.z =
      block (c.code.take j) (Adapter.merge c a.z os m) := by
    simp only [block,List.map_map]
    exact List.map_congr_left fun o ho => (prior o ho).symm
  have eq₂ : block os (Adapter.row c m os) = block os (Adapter.merge c a.z os m) := by
    unfold block
    apply List.map_congr_left
    intro u hu
    rw [Adapter.row,ite_eq_left hu,Adapter.merge,ite_eq_left hu]
  rw [prefixRows,prefixRows,eq₁,eq₂,List.append_assoc]
  change block c.code a.c ++ _ = block c.code a.c ++ _
  rw [← split]
  simp only [block,List.map_append]


structure Rows (l : Log γ d) (i : Fin d.n) (a : Batch γ d t) (zs : List ℤ) : Prop where
  masks : maskOK c x w l i a.mask
  inputs : inputOK c x w l i a
  kings : stores c l i zs

def gates (l : Log γ d) (i : Fin d.n) (a : Batch γ d t) (j : ℕ) :=
  Rows c x w l i a (prefixRows c a (c.code.take j))

def full (l : Log γ d) (i : Fin d.n) (a : Batch γ d t) :=
  Rows c x w l i a (prefixRows c a c.code)

def differences (l : Log γ d) (i : Fin d.n) (a : Batch γ d t) (de : Diff (K γ d t)) :=
  Rows c x w l i a (lastRows c a de)

def job (l : Log γ d) (i : Fin d.n) (a : Batch γ d t) : Job γ d t → Prop
  | .auxiliary => maskOK c x w l i a.mask ∧ stores c l i []
  | .layer j _ => gates c x w l i a j
  | .differences => full c x w l i a

def testing (l : Log γ d) (i : Fin d.n) : Clock γ d t → Prop
  | .test a de => differences c x w l i a de
  | _ => False

def fullRelease (l : Log γ d) (i : Fin d.n) : Clock γ d t → Prop
  | .released a de _ => differences c x w l i a de
  | _ => False

/-- The unfinished groups contain first the outgoing message and
then both the completed packet and the reply. The reply becomes an
arithmetic operand only after the check returns. -/
def ready (l : Log γ d) (i : Fin d.n) (h : Clock γ d t) : Stage γ d t → Prop
  | .masks | .maskCall _ => l.mail = []
  | .openToKing a => job c x w l i h.data a
  | .respond a _ _ => ∃ hist sent, l.mail = hist ++ [sent] ∧
      job c x w {l with mail := hist} i h.data a
  | .replyCall a n ms => ∃ hist sent done,
      l.mail = (hist ++ [sent]) ++ [done,fromKing c n ms] ∧
      job c x w {l with mail := hist} i h.data a
  | .inputs aux | .inputCall aux _ => maskOK c x w l i h.data.mask ∧ stores c l i (block c.code aux)
  | .challenge => full c x w l i h.data
  | .prelim de => differences c x w l i h.data de
  | .residual => testing c x w l i h
  | .release => fullRelease c x w l i h
  | .reconstruct .. | .ballot .. | .readDecision => True

theorem next {j : ℕ} {a : Batch γ d t} (bound : j ≤ c.code.length)
    (proof : gates c x w l i a j) :
    ready c x w l i (.gates a j) (nextLayer c j a.z) := by
  rw [nextLayer]
  split
  · exact proof
  · have eq : j = c.code.length := by omega
    subst j
    rw [gates,List.take_length] at proof
    exact proof

theorem throughLayer (live : i ∉ r) (king : Fin d.n) (ms : Frames) {j : ℕ}
    (a : Batch γ d t) (hi : j < c.code.length)
    {hist : List (Inbox d)} {sent done : Inbox d}
    (actual : l.mail = (hist ++ [sent]) ++
      [done,fromKing c (available c.code j - j) ms])
    (old : gates c x w {l with mail := hist} i a j) :
    let k := available c.code j
    let os := (c.code.take k).drop j
    let m := replies r king ms os
    gates c x w l i {a with z := Adapter.merge c a.z os m} k := by
  intro k os m
  have le : j ≤ k := (lt_available _ hi).le
  have nd : (ids os).Nodup := by
    unfold os ids
    rw [List.map_drop,List.map_take]
    exact (c.unique.sublist (List.take_sublist _ _)).sublist (List.drop_sublist _ _)
  have size : os.length = available c.code j - j := by
    simp only [os,k,List.length_drop,List.length_take,min_eq_left (available_le _ _)]
  refine ⟨old.masks,old.inputs,?_⟩
  rw [← extended c a m le]
  rw [← size] at actual
  exact addReply c actual old.kings (oneBlock c king ms live os nd)

end CRTActive.Hybrid.Wire.Residues
