module
public import Coin13.Main

@[expose] public section

/-!
# Fail-stop adversaries as interactive strategies

An operational model of a static rushing fail-stop adversary, and the proof that the
deviations used by the lower bound (`Protocol.attackOut`) and the crash schedules used by
the agreement hypothesis (`Protocol.run`) are executions against such adversaries.
Consequently bias and agreement bounds against all fail-stop adversaries
(`Protocol.FailStopSecure`) imply `Protocol.Secure`, and the lower bound follows from the
operational hypothesis.
-/

namespace Coin13

open Finset

universe u v w

/-- A static rushing fail-stop adversary corrupting the set `C`.

Its initial memory is computed from the tapes of the corrupted parties.  In every round it
receives its memory, the public transcript so far and the messages that the protocol
prescribes for the current round.  For the honest parties these are their actual broadcasts
of this round, which a rushing adversary sees before it moves.  For the corrupted parties
they are functions of the corrupted tapes and the transcript, which the adversary knows.
It returns its new memory and the set of parties to silence in this round.  Only corrupted
parties can be silenced, and a corrupted party that is not silenced broadcasts the
prescribed message. -/
structure FailStop (ι : Type u) (T : ι → Type v) (Msg : Type w) (C : Finset ι) where
  /-- memory of the adversary -/
  State : Type (max u v)
  /-- initial memory, from the corrupted tapes -/
  init : (∀ j : {j : ι // j ∈ C}, T j.1) → State
  /-- the move in one round -/
  act : State → List (ι → Option Msg) → (ι → Msg) → State × (ι → Bool)

namespace Protocol

variable {ι : Type u} {T : ι → Type v} {Msg : Type w} (P : Protocol ι T Msg)

theorem hon_length (ω : ∀ j, T j) : ∀ s, (P.hon ω s).length = s := by
  intro s
  induction s with
  | zero => rfl
  | succ s ih => simp only [hon, List.length_cons, ih]

theorem run_length [LinearOrder ι] (ω : ∀ j, T j) (S : Finset ι) (t : ℕ) :
    ∀ s, (P.run ω S t s).length = s := by
  intro s
  induction s with
  | zero => rfl
  | succ s ih => simp only [run, List.length_cons, ih]

end Protocol

namespace FailStop

section Exec

variable {ι : Type u} [DecidableEq ι] {T : ι → Type v} {Msg : Type w} {C : Finset ι}

/-- One round of the execution of `P` against `adv`, from memory and transcript `c`. -/
def step (adv : FailStop ι T Msg C) (P : Protocol ι T Msg) (ω : ∀ j, T j)
    (c : adv.State × List (ι → Option Msg)) : adv.State × List (ι → Option Msg) :=
  ((adv.act c.1 c.2 (fun j => P.send j (ω j) c.2)).1,
    (fun j => if j ∈ C ∧ (adv.act c.1 c.2 (fun j => P.send j (ω j) c.2)).2 j = true then none
      else some (P.send j (ω j) c.2)) :: c.2)

theorem step_mk (adv : FailStop ι T Msg C) (P : Protocol ι T Msg) (ω : ∀ j, T j)
    (σ : adv.State) (h : List (ι → Option Msg)) :
    adv.step P ω (σ, h) = ((adv.act σ h (fun j => P.send j (ω j) h)).1,
      (fun j => if j ∈ C ∧ (adv.act σ h (fun j => P.send j (ω j) h)).2 j = true then none
        else some (P.send j (ω j) h)) :: h) := rfl

/-- Memory and transcript after `s` rounds of the execution of `P` against `adv` on the
tapes `ω`. -/
def exec (adv : FailStop ι T Msg C) (P : Protocol ι T Msg) (ω : ∀ j, T j) :
    ℕ → adv.State × List (ι → Option Msg)
  | 0 => (adv.init (fun j => ω j.1), [])
  | s + 1 => adv.step P ω (exec adv P ω s)

/-- Output bit of party `i` at the end of the execution against `adv`. -/
noncomputable def outR (adv : FailStop ι T Msg C) (P : Protocol ι T Msg) (i : ι)
    (ω : ∀ j, T j) : ℝ :=
  if P.out i (ω i) (adv.exec P ω P.r).2 then 1 else 0

end Exec

section Crash

variable {ι : Type u} [LinearOrder ι] [Fintype ι] {T : ι → Type v} {Msg : Type w}

/-- The adversary that corrupts the parties outside `S` and silences all of them from round
`t + 1` on. -/
def crash (S : Finset ι) (t : ℕ) : FailStop ι T Msg Sᶜ where
  State := PUnit
  init := fun _ => PUnit.unit
  act := fun σ h _ => (σ, fun _ => decide (t ≤ h.length))

theorem crash_exec (P : Protocol ι T Msg) (S : Finset ι) (t : ℕ) (ω : ∀ j, T j) :
    ∀ s, ((crash S t : FailStop ι T Msg Sᶜ).exec P ω s).2 = P.run ω S t s := by
  intro s
  induction s with
  | zero => rfl
  | succ s ih =>
    have e : ((crash S t : FailStop ι T Msg Sᶜ).exec P ω (s + 1)).2
        = (fun j => if j ∈ Sᶜ ∧
              decide (t ≤ ((crash S t : FailStop ι T Msg Sᶜ).exec P ω s).2.length) = true
            then none
            else some (P.send j (ω j) ((crash S t : FailStop ι T Msg Sᶜ).exec P ω s).2))
          :: ((crash S t : FailStop ι T Msg Sᶜ).exec P ω s).2 := rfl
    rw [e, ih, P.run_length]
    show _ = (fun j => if j ∈ S ∨ s < t then some (P.send j (ω j) (P.run ω S t s)) else none)
      :: P.run ω S t s
    congr 1
    funext j
    by_cases hj : j ∈ S
    · have h1 : ¬(j ∈ Sᶜ ∧ decide (t ≤ s) = true) := fun h => (Finset.mem_compl.mp h.1) hj
      rw [ite_eq_right h1, ite_eq_left (Or.inl hj)]
    · by_cases hst : s < t
      · have h1 : ¬(j ∈ Sᶜ ∧ decide (t ≤ s) = true) := fun h =>
          absurd (of_decide_eq_true h.2) (not_le.mpr hst)
        rw [ite_eq_right h1, ite_eq_left (Or.inr hst)]
      · have h1 : j ∈ Sᶜ ∧ decide (t ≤ s) = true :=
          ⟨Finset.mem_compl.mpr hj, decide_eq_true (not_lt.mp hst)⟩
        rw [ite_eq_left h1, ite_eq_right (not_or.mpr ⟨hj, hst⟩)]

/-- The crash adversary realizes the cutoff executions. -/
theorem crash_outR (P : Protocol ι T Msg) (S : Finset ι) (t : ℕ) (i : ι) (ω : ∀ j, T j) :
    (crash S t : FailStop ι T Msg Sᶜ).outR P i ω = P.outS i S t ω := by
  unfold outR Protocol.outS
  rw [crash_exec]

/-- The stop rule of the attack: some tape assignment consistent with the corrupted tapes
`c` has honest transcript `h'` and satisfies the stop event of the current round. -/
def attackRule (P : Protocol ι T Msg) (i : ι) (A : ℕ → (∀ j, T j) → Prop)
    (c : ∀ j : {j : ι // j ∈ Finset.univ.erase i}, T j.1) (h' : List (ι → Option Msg)) :
    Prop :=
  ∃ ω : ∀ j, T j, (fun j : {j : ι // j ∈ Finset.univ.erase i} => ω j.1) = c ∧
    P.hon ω h'.length = h' ∧ A (h'.length - 1) ω

open Classical in
/-- The adversary behind `Protocol.attackOut`.  It corrupts everybody except `i`, remembers
the corrupted tapes and whether it has stopped.  In each round, before stopping, it forms
the prospective honest transcript through the current round from the prescribed messages
and checks the stop event.  On a stop it silences the parties outside `S`, from the current
round on if `d = 1` and from the next round on otherwise. -/
noncomputable def attack (P : Protocol ι T Msg) (i : ι) (S : Finset ι) (d : ℕ)
    (A : ℕ → (∀ j, T j) → Prop) : FailStop ι T Msg (Finset.univ.erase i) where
  State := (∀ j : {j : ι // j ∈ Finset.univ.erase i}, T j.1) × Bool
  init := fun c => (c, false)
  act := fun σ h m =>
    if σ.2 = true then (σ, fun j => decide (j ∉ S))
    else if attackRule P i A σ.1 ((fun j => some (m j)) :: h) then
      ((σ.1, true), fun j => decide (d = 1 ∧ j ∉ S))
    else (σ, fun _ => false)

open Classical in
theorem attack_act_stopped (P : Protocol ι T Msg) (i : ι) (S : Finset ι) (d : ℕ)
    (A : ℕ → (∀ j, T j) → Prop) (c : ∀ j : {j : ι // j ∈ Finset.univ.erase i}, T j.1)
    (h : List (ι → Option Msg)) (m : ι → Msg) :
    (attack P i S d A).act (c, true) h m = ((c, true), fun j => decide (j ∉ S)) := by
  have e : (attack P i S d A).act (c, true) h m
      = if (true = true) then ((c, true), fun j => decide (j ∉ S))
        else if attackRule P i A c ((fun j => some (m j)) :: h) then
          ((c, true), fun j => decide (d = 1 ∧ j ∉ S))
        else ((c, true), fun _ => false) := rfl
  rw [e, ite_eq_left rfl]

open Classical in
theorem attack_act_fire (P : Protocol ι T Msg) (i : ι) (S : Finset ι) (d : ℕ)
    (A : ℕ → (∀ j, T j) → Prop) (c : ∀ j : {j : ι // j ∈ Finset.univ.erase i}, T j.1)
    (h : List (ι → Option Msg)) (m : ι → Msg)
    (hrule : attackRule P i A c ((fun j => some (m j)) :: h)) :
    (attack P i S d A).act (c, false) h m
      = ((c, true), fun j => decide (d = 1 ∧ j ∉ S)) := by
  have e : (attack P i S d A).act (c, false) h m
      = if (false = true) then ((c, false), fun j => decide (j ∉ S))
        else if attackRule P i A c ((fun j => some (m j)) :: h) then
          ((c, true), fun j => decide (d = 1 ∧ j ∉ S))
        else ((c, false), fun _ => false) := rfl
  rw [e, ite_eq_right Bool.false_ne_true, ite_eq_left hrule]

open Classical in
theorem attack_act_wait (P : Protocol ι T Msg) (i : ι) (S : Finset ι) (d : ℕ)
    (A : ℕ → (∀ j, T j) → Prop) (c : ∀ j : {j : ι // j ∈ Finset.univ.erase i}, T j.1)
    (h : List (ι → Option Msg)) (m : ι → Msg)
    (hrule : ¬attackRule P i A c ((fun j => some (m j)) :: h)) :
    (attack P i S d A).act (c, false) h m = ((c, false), fun _ => false) := by
  have e : (attack P i S d A).act (c, false) h m
      = if (false = true) then ((c, false), fun j => decide (j ∉ S))
        else if attackRule P i A c ((fun j => some (m j)) :: h) then
          ((c, true), fun j => decide (d = 1 ∧ j ∉ S))
        else ((c, false), fun _ => false) := rfl
  rw [e, ite_eq_right Bool.false_ne_true, ite_eq_right hrule]

end Crash

section Attack

variable {ι : Type u} [LinearOrder ι] [Fintype ι] {T : ι → Type v}
  {Msg : Type w}

/-- **Simulation invariant.**  After `s` rounds against the attack adversary, either no stop
event has occurred and the transcript is the honest one, or a stop event occurred in round
`s' + 1` and the transcript is the cutoff execution with cutoff `s' + 1 - d`. -/
theorem attack_exec (P : Protocol ι T Msg) (i : ι) (S : Finset ι) (hi : i ∈ S) (d : ℕ)
    (hd : d ≤ 1) (A : ℕ → (∀ j, T j) → Prop)
    (hA : ∀ s, s < P.r → ∀ ω ω', Indist P.same i (s + 1) ω ω' → (A s ω ↔ A s ω'))
    (ω : ∀ j, T j) :
    ∀ s, s ≤ P.r →
      ((∀ s', s' < s → ¬A s' ω) ∧
        (attack P i S d A).exec P ω s = ((fun j : {j : ι // j ∈ Finset.univ.erase i} => ω j.1, false), P.hon ω s)) ∨
      (∃ s', s' < s ∧ A s' ω ∧
        (attack P i S d A).exec P ω s
          = ((fun j : {j : ι // j ∈ Finset.univ.erase i} => ω j.1, true), P.run ω S (s' + 1 - d) s)) := by
  have hmem : ∀ j, j ∉ S → j ∈ Finset.univ.erase i := by
    intro j hj
    rw [Finset.mem_erase]
    exact ⟨fun h => hj (h ▸ hi), Finset.mem_univ j⟩
  intro s
  induction s with
  | zero =>
    intro _
    exact Or.inl ⟨fun s' hs' => absurd hs' (Nat.not_lt_zero s'), rfl⟩
  | succ s ih =>
    intro hs
    have hsr : s < P.r := hs
    rcases ih (Nat.le_of_lt hsr) with ⟨hno, hex⟩ | ⟨s', hs', hAs', hex⟩
    · -- not stopped before round `s + 1`
      have hstep : (attack P i S d A).exec P ω (s + 1)
          = (attack P i S d A).step P ω ((fun j : {j : ι // j ∈ Finset.univ.erase i} => ω j.1, false), P.hon ω s) := by
        show (attack P i S d A).step P ω ((attack P i S d A).exec P ω s) = _
        rw [hex]
        rfl
      by_cases hAs : A s ω
      · -- the stop event occurs in round `s + 1`
        refine Or.inr ⟨s, Nat.lt_succ_self s, hAs, ?_⟩
        have hrule : attackRule P i A (fun j : {j : ι // j ∈ Finset.univ.erase i} => ω j.1)
            ((fun j => some (P.send j (ω j) (P.hon ω s))) :: P.hon ω s) := by
          refine ⟨ω, rfl, ?_, ?_⟩
          · rw [List.length_cons, P.hon_length]
            rfl
          · rw [List.length_cons, P.hon_length]
            exact hAs
        erw [hstep, step_mk, attack_act_fire P i S d A _ _ _ hrule]
        have hrun : P.run ω S (s + 1 - d) (s + 1)
            = (fun j => if j ∈ S ∨ s < s + 1 - d then some (P.send j (ω j) (P.hon ω s))
                else none) :: P.hon ω s := by
          show (fun j => if j ∈ S ∨ s < s + 1 - d
              then some (P.send j (ω j) (P.run ω S (s + 1 - d) s)) else none)
            :: P.run ω S (s + 1 - d) s = _
          rw [P.run_eq_hon ω S (s + 1 - d) s (by omega)]
        rw [hrun]
        refine Prod.ext rfl ?_
        show (fun j => if j ∈ Finset.univ.erase i ∧ decide (d = 1 ∧ j ∉ S) = true then none
            else some (P.send j (ω j) (P.hon ω s))) :: P.hon ω s = _
        congr 1
        funext j
        by_cases hjS : j ∈ S
        · have h1 : ¬(j ∈ Finset.univ.erase i ∧ decide (d = 1 ∧ j ∉ S) = true) := fun h =>
            (of_decide_eq_true h.2).2 hjS
          rw [ite_eq_right h1, ite_eq_left (Or.inl hjS)]
        · by_cases hd1 : d = 1
          · have h1 : j ∈ Finset.univ.erase i ∧ decide (d = 1 ∧ j ∉ S) = true :=
              ⟨hmem j hjS, decide_eq_true ⟨hd1, hjS⟩⟩
            have h2 : ¬(j ∈ S ∨ s < s + 1 - d) := by
              rw [not_or]
              exact ⟨hjS, by omega⟩
            rw [ite_eq_left h1, ite_eq_right h2]
          · have h1 : ¬(j ∈ Finset.univ.erase i ∧ decide (d = 1 ∧ j ∉ S) = true) := fun h =>
              hd1 (of_decide_eq_true h.2).1
            have h2 : j ∈ S ∨ s < s + 1 - d := Or.inr (by omega)
            rw [ite_eq_right h1, ite_eq_left h2]
      · -- no stop event in round `s + 1`
        have hrule : ¬attackRule P i A (fun j : {j : ι // j ∈ Finset.univ.erase i} => ω j.1)
            ((fun j => some (P.send j (ω j) (P.hon ω s))) :: P.hon ω s) := by
          rintro ⟨ω', hc, hh, hA'⟩
          rw [List.length_cons, P.hon_length] at hh hA'
          have hind : Indist P.same i (s + 1) ω' ω := by
            refine ⟨fun j hj => ?_, hh⟩
            exact congrFun hc ⟨j, Finset.mem_erase.mpr ⟨hj, Finset.mem_univ j⟩⟩
          exact hAs ((hA s hsr ω' ω hind).mp hA')
        refine Or.inl ⟨?_, ?_⟩
        · intro s' hs'
          rcases Nat.lt_succ_iff_lt_or_eq.mp hs' with h | h
          · exact hno s' h
          · rw [h]
            exact hAs
        · erw [hstep, step_mk, attack_act_wait P i S d A _ _ _ hrule]
          refine Prod.ext rfl ?_
          show (fun j => if j ∈ Finset.univ.erase i ∧ false = true then none
              else some (P.send j (ω j) (P.hon ω s))) :: P.hon ω s
            = (fun j => some (P.send j (ω j) (P.hon ω s))) :: P.hon ω s
          congr 1
          funext j
          rw [ite_eq_right (fun h => Bool.false_ne_true h.2)]
    · -- already stopped in round `s' + 1`
      refine Or.inr ⟨s', Nat.lt_succ_of_lt hs', hAs', ?_⟩
      show (attack P i S d A).step P ω ((attack P i S d A).exec P ω s) = _
      erw [hex, step_mk, attack_act_stopped]
      refine Prod.ext rfl ?_
      show (fun j => if j ∈ Finset.univ.erase i ∧ decide (j ∉ S) = true then none
          else some (P.send j (ω j) (P.run ω S (s' + 1 - d) s))) :: P.run ω S (s' + 1 - d) s
        = (fun j => if j ∈ S ∨ s < s' + 1 - d
            then some (P.send j (ω j) (P.run ω S (s' + 1 - d) s)) else none)
          :: P.run ω S (s' + 1 - d) s
      congr 1
      funext j
      by_cases hjS : j ∈ S
      · have h1 : ¬(j ∈ Finset.univ.erase i ∧ decide (j ∉ S) = true) := fun h =>
          (of_decide_eq_true h.2) hjS
        rw [ite_eq_right h1, ite_eq_left (Or.inl hjS)]
      · have h1 : j ∈ Finset.univ.erase i ∧ decide (j ∉ S) = true :=
          ⟨hmem j hjS, decide_eq_true hjS⟩
        have h2 : ¬(j ∈ S ∨ s < s' + 1 - d) := by
          rw [not_or]
          exact ⟨hjS, by omega⟩
        rw [ite_eq_left h1, ite_eq_right h2]

/-- **The attack adversary realizes the deviation.**  For pairwise exclusive stop events that
the coalition can decide online, the output of the honest party in the execution against
`attack` is `Protocol.attackOut`. -/
theorem attack_outR (P : Protocol ι T Msg) (i : ι) (S : Finset ι) (hi : i ∈ S) (d : ℕ)
    (hd : d ≤ 1) (A : ℕ → (∀ j, T j) → Prop)
    (hA : ∀ s, s < P.r → ∀ ω ω', Indist P.same i (s + 1) ω ω' → (A s ω ↔ A s ω'))
    (hdisj : ∀ ω s s', A s ω → A s' ω → s = s') (ω : ∀ j, T j) :
    (attack P i S d A).outR P i ω = P.attackOut i S d A ω := by
  rcases attack_exec P i S hi d hd A hA ω P.r le_rfl with ⟨hno, hex⟩ | ⟨s', hs', hAs', hex⟩
  · have h1 : (attack P i S d A).outR P i ω = P.outH i ω := by
      unfold outR Protocol.outH
      rw [hex]
    have h2 : P.attackOut i S d A ω = P.outH i ω := by
      unfold Protocol.attackOut
      rw [Finset.sum_eq_zero, add_zero]
      intro s hs
      rw [ite_eq_right (hno s (Finset.mem_range.mp hs))]
    rw [h1, h2]
  · have h1 : (attack P i S d A).outR P i ω = P.outS i S (s' + 1 - d) ω := by
      unfold outR Protocol.outS
      rw [hex]
    have h2 : P.attackOut i S d A ω = P.outS i S (s' + 1 - d) ω := by
      unfold Protocol.attackOut
      rw [Finset.sum_eq_single s']
      · rw [ite_eq_left hAs']
        ring
      · intro s _ hne
        rw [ite_eq_right (fun h => hne (hdisj ω s s' h hAs'))]
      · intro h
        exact absurd (Finset.mem_range.mpr hs') h
    rw [h1, h2]

end Attack

end FailStop

namespace Protocol

variable {ι : Type u} [LinearOrder ι] [Fintype ι] {T : ι → Type v} [∀ i, Fintype (T i)]
  {Msg : Type w} {P : Protocol ι T Msg} {e δ : ℝ}

/-- Security against static rushing fail-stop adversaries: whatever set `C` is corrupted and
whatever the strategy, every honest party's output has bias at most `e`, and any two honest
parties disagree with probability at most `δ`. -/
structure FailStopSecure (P : Protocol ι T Msg) (e δ : ℝ) : Prop where
  bias : ∀ (C : Finset ι) (adv : FailStop ι T Msg C) (i : ι), i ∉ C →
    |E (adv.outR P i) - 1 / 2| ≤ e
  agree : ∀ (C : Finset ι) (adv : FailStop ι T Msg C) (i j : ι), i ∉ C → j ∉ C →
    E (fun ω => |adv.outR P i ω - adv.outR P j ω|) ≤ δ

/-- Security against fail-stop adversaries implies the security notion used by the lower
bound: the deviations and crash schedules are executions against fail-stop adversaries. -/
theorem FailStopSecure.secure (h : P.FailStopSecure e δ) : P.Secure e δ where
  bias := by
    intro i S hi d hd A hA hdisj
    have h1 := h.bias (Finset.univ.erase i) (FailStop.attack P i S d A) i
      (fun hmem => (Finset.mem_erase.mp hmem).1 rfl)
    have e1 : (FailStop.attack P i S d A).outR P i = P.attackOut i S d A :=
      funext fun ω => FailStop.attack_outR P i S hi d hd A hA hdisj ω
    rwa [e1] at h1
  agree := by
    intro S t _ i hi j hj
    have h1 := h.agree Sᶜ (FailStop.crash S t) i j
      (fun hmem => (Finset.mem_compl.mp hmem) hi) (fun hmem => (Finset.mem_compl.mp hmem) hj)
    simpa only [FailStop.crash_outR] using h1

variable [∀ i, Nonempty (T i)]

/-- **Capped-product inequality from security against fail-stop adversaries.** -/
theorem FailStopSecure.capped (h : P.FailStopSecure e δ) (hr : 1 ≤ P.r) {p ρ C : ℝ}
    (hp : 1 < p) (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) (hC : 0 ≤ C) (hsc : ScalarIneq p C) (m : ℕ)
    (hn : 2 * m + 3 ≤ Fintype.card ι) {H : ℝ} (hH : 0 < H) :
    1 / 4 ≤ 5 * P.epsOf e δ + δ
      + 2 * H * (P.epsOf e δ + Wbound p ρ C (P.epsOf e δ) m ^ (1 / p))
      + 2 * P.r * Wbound p ρ C (P.epsOf e δ) m ^ (1 / p) / H :=
  h.secure.capped hr hp hρ0 hρ1 hC hsc m hn hH

/-- **Lemma `paths` from security against fail-stop adversaries**, with explicit
constants. -/
theorem FailStopSecure.paths_bound (h : P.FailStopSecure e δ) (hr : 1 ≤ P.r) {p ρ C : ℝ}
    (hp : 1 < p) (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) (hC : 0 ≤ C) (hsc : ScalarIneq p C)
    (ha1 : contr p ρ C < 1) (m : ℕ) (hn : 2 * m + 3 ≤ Fintype.card ι) :
    (48 * Real.sqrt P.r) ^ (-p) ≤
      contr p ρ C ^ m + max 1 (2 * p * ρ / (1 - contr p ρ C)) * P.epsOf e δ :=
  h.secure.paths_bound hr hp hρ0 hρ1 hC hsc ha1 m hn

end Protocol

end Coin13
