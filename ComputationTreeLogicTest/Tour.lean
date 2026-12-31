/-
Copyright (c) 2026 Moritz Brantner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Moritz Brantner
-/
import ComputationTreeLogic
import Mathlib.Data.Finset.Sort
import Mathlib.Tactic.FinCases

/-!
# Can I get a coffee, or will I?

There is a coffee machine in the corridor. One can put in a coin, get it back, or let the machine
brew. *Can* it happen that a cup comes out? Yes. *Must* it happen? No: one may take the coin back
every time, or never put one in.

Both questions are about the future, but the machine has many futures. At each moment several
things can happen next, and the possible courses of events branch like a tree. **Computation tree
logic** (CTL) puts the difference between “can” and “must” into each statement about the future.

One use of it is to have a computer check the plan of a machine. This library contains such a
program, a **model checker**, together with the proof that its answers are right.
-/

namespace ComputationTreeLogicTest.Tour

open ComputationTreeLogic Formula TransitionSystem

/-!
# The machine

A machine is given by its states, the possible steps, and what can be seen in each state. There
must always be a next step.

```figure
idle (0,0) "idle" "0" .accent
paid (1.4,0) "paid" "1"
brewing (2.8,0) "brewing" "2"
cup (4.2,0) "cup" "3"
idle -> idle
idle -> paid "coin"
paid -> idle "coin back" .curve
paid -> brewing
brewing -> brewing
brewing -> cup
cup -> idle .curve
caption: One may wait as idle, and brewing may take any number of steps.
```
-/

inductive Sign | idle | paid | brewing | cup
  deriving DecidableEq

open Sign

abbrev machine : TransitionSystem (Fin 4) Sign :=
  .ofSuccessors ![{0, 1}, {0, 2}, {2, 3}, {0}] (by decide)
    ![{idle}, {paid}, {brewing}, {cup}]

/-!
# Can and must

Each temporal word has two letters. The first says for which futures: `E` for some, `A` for all.
The second says when: `F` at some time, `G` at all times, `X` in the next step, `U` until. So `ef
φ` means that `φ` can become true, and `af φ` that it must.
-/

example {State Atom : Type} {M : TransitionSystem State Atom} {s : State}
    {φ : Formula Atom} :
    (Holds M s φ.ef ↔ ∃ π ∈ M.paths s, ∃ n, Holds M (π n) φ) ∧
      (Holds M s φ.af ↔ ∀ π ∈ M.paths s, ∃ n, Holds M (π n) φ) :=
  ⟨holds_ef, holds_af⟩

/-- A cup can come, but it need not. -/
example : Holds machine 0 (ef (.atom cup)) ∧ ¬ Holds machine 0 (af (.atom cup)) := by
  decide

/-- No way leads to a cup without a coin: one cannot stay unpaid until the cup comes. -/
example : Holds machine 0 (neg (.eu (neg (.atom paid)) (.atom cup))) := by decide

/-- Wherever one is, one can always get back to the start. -/
example : Holds machine 0 (ag (ef (.atom idle))) := by decide

/-!
The model checker `check` returns all states in which a formula is true. That it is correct is a
theorem about all finite machines and all formulas. This is why `decide` can prove the claims
above.
-/

/-- Where does every next step lead back to the start? Only where the cup is ready. -/
example : check machine (ax (.atom idle)) = {3} := by decide

example {State Atom : Type} [Fintype State] [DecidableEq State]
    (M : TransitionSystem State Atom) [DecidableRel M.step]
    [∀ s a, Decidable (a ∈ M.label s)] {φ : Formula Atom} {s : State} :
    s ∈ check M φ ↔ Holds M s φ :=
  mem_check M

/-!
# How the checker finds its answer

In which states can a cup still come? Start with the state in which it is there. Add all states
from which one step leads into the set found so far. Repeat this until nothing changes.
-/

def round (found : Finset (Fin 4)) : Finset (Fin 4) :=
  check machine (.atom cup) ∪ machine.preSomeFinset found

/-- info: [[], [3], [2, 3], [1, 2, 3], [0, 1, 2, 3], [0, 1, 2, 3]] -/
#guard_msgs in
#eval (List.range 6).map fun n => (round^[n] ∅).sort

/-!
Behind this is a theorem that also holds for infinite machines. The states in which `ef φ` is true
are the **least** set that contains the states with `φ` and all states with a step into the set.
For “always” one starts with all states and removes some, and gets the **greatest** set of its
kind.
-/

example {State Atom : Type} (M : TransitionSystem State Atom) (φ : Formula Atom) :
    sat M φ.ef = (stepEF M (sat M φ)).lfp ∧ sat M φ.ag = (stepAG M (sat M φ)).gfp :=
  ⟨sat_ef M φ, sat_ag M φ⟩

/-!
# A defect that no film shows

Now a second machine. While it brews, something can break. It then goes on humming for ever. From
the outside this looks like brewing.
-/

abbrev defective : TransitionSystem (Fin 5) Sign :=
  .ofSuccessors ![{0, 1}, {0, 2}, {2, 3, 4}, {0}, {4}] (by decide)
    ![{idle}, {paid}, {brewing}, {cup}, {brewing}]

/-!
Suppose that you could film each machine in all its possible courses, without end. You would get
the same films. For the good machine can also brew for ever, if it is unlucky again and again.
-/

theorem same_films : traces machine 0 = traces defective 0 := by
  apply Set.Subset.antisymm
  · rintro film ⟨π, ⟨h0, hstep⟩, hfilm⟩
    refine ⟨fun n => (π n).castSucc, ⟨by simp [h0], fun n => ?_⟩, fun n => ?_⟩
    · exact (by decide : ∀ s t, machine.step s t →
        defective.step s.castSucc t.castSucc) _ _ (hstep n)
    · rw [hfilm]
      dsimp only
      generalize π n = s
      fin_cases s <;> rfl
  · rintro film ⟨π, ⟨h0, hstep⟩, hfilm⟩
    let repair : Fin 5 → Fin 4 := ![0, 1, 2, 3, 2]
    refine ⟨fun n => repair (π n), ⟨by simp [h0, repair], fun n => ?_⟩, fun n => ?_⟩
    · exact (by decide : ∀ s t, defective.step s t →
        machine.step (![0, 1, 2, 3, 2] s) (![0, 1, 2, 3, 2] t)) _ _ (hstep n)
    · rw [hfilm]
      dsimp only
      generalize π n = s
      fin_cases s <;> rfl

/-!
Still they differ. The good machine always *can* get back to the start, even if it does not. The
defective one cannot, once it is broken. CTL can say that, since it speaks about possibilities at
each moment.
-/

example : Holds machine 0 (ag (ef (.atom idle))) ∧
    ¬ Holds defective 0 (ag (ef (.atom idle))) := by decide

/-!
So this formula is not a condition on single films. No such condition, in whatever language,
expresses “one can always get back”.
-/

example (a : Sign) :
    ¬ ∃ P : Set (ℕ → Set Sign), ∀ (M : TransitionSystem Bool Sign) (s : Bool),
      Holds M s (ef (.atom a)).ag ↔ traces M s ⊆ P :=
  not_exists_property_ag_ef a

/-!
# What CTL cannot say

The opposite can happen as well. “In every film, the machine is idle from some time on” is a
condition on single films. No CTL formula expresses it, not even if one only looks at finite
machines.
-/

example : ¬ ∃ φ : Formula Sign, ∀ (State : Type) [Finite State]
    (M : TransitionSystem State Sign) (s : State),
    Holds M s φ ↔ traces M s ⊆ almostAlways idle :=
  not_exists_formula_almostAlways idle

/-!
The formula `af (ag (atom idle))` comes close, but it says more: in every future there comes a
moment from which on the machine not only stays idle, but could not do anything else.

# When two machines are the same for CTL

A **bisimulation** pairs the states of two machines. Paired states look the same, and each step of
one can be answered by a step of the other, so that one is again in paired states. If each state
has only finitely many next states, then two states satisfy the same formulas exactly if a
bisimulation pairs them. The good and the defective machine are not paired, for we have found a
formula that separates them.
-/

example : ¬ Bisimilar machine defective 0 0 := fun h =>
  absurd (h.holds_iff (ag (ef (.atom idle)))) (by decide)

end ComputationTreeLogicTest.Tour
