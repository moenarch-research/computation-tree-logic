/-
Copyright (c) 2026 Moritz Brantner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Moritz Brantner
-/
import ComputationTreeLogic

/-! Worked examples: a microwave oven, mutual exclusion for two processes, and the separation of
CTL operators that differ only in the order of their path quantifiers. -/

namespace ComputationTreeLogicTest

open ComputationTreeLogic Formula TransitionSystem

/-! ### A microwave oven -/

/-- What can be true of the oven. -/
inductive Oven
  | closed
  | heat
  deriving DecidableEq

open Oven

/-- State 0: open. State 1: closed. State 2: closed and heating. The door can be opened only when
the oven does not heat. -/
abbrev oven : TransitionSystem (Fin 3) Oven :=
  .ofSuccessors ![{1}, {0, 2}, {1}] (by decide) ![∅, {closed}, {closed, heat}]

/-- The oven never heats with the door open. -/
example : Holds oven 0 (ag (.imp (.atom heat) (.atom closed))) := by decide

/-- One can always get to a state where it heats, but it need not come to that. -/
example : Holds oven 0 (ef (.atom heat)).ag ∧ ¬ Holds oven 0 (af (.atom heat)) := by decide

/-- After heating, the next state is always closed and not heating. -/
example : Holds oven 0
    (ag (.imp (.atom heat) (ax ((atom closed).conj (neg (.atom heat)))))) := by decide

/-- The door stays closed until it stops heating. -/
example : Holds oven 2 (au (.atom closed) (neg (.atom heat))) := by decide

/-- The model checker returns the set of all states with the property. -/
example : check oven (.ex (.atom heat)) = {1} ∧
    check oven (.eg (.atom closed)) = {1, 2} ∧
    check oven (.eu (neg (.atom heat)) (.atom heat)) = {0, 1, 2} := by decide

/-! ### Mutual exclusion -/

/-- What a process is doing. -/
inductive Phase
  | idle
  | waiting
  | critical
  deriving DecidableEq

open Phase

/-- The states of two processes with a lock, without the state in which both are critical. The
numbers stand for: 0 both idle, 1 first waiting, 2 second waiting, 3 both waiting, 4 first
critical, 5 second critical, 6 first critical and second waiting, 7 first waiting and second
critical. -/
def phases : Fin 8 → Phase × Phase :=
  ![(idle, idle), (waiting, idle), (idle, waiting), (waiting, waiting), (critical, idle),
    (idle, critical), (critical, waiting), (waiting, critical)]

/-- The processes move one at a time; the lock is given to either of the waiting processes. -/
abbrev lock : TransitionSystem (Fin 8) (Bool × Phase) :=
  .ofSuccessors ![{1, 2}, {3, 4}, {3, 5}, {6, 7}, {0, 6}, {0, 7}, {2}, {1}] (by decide)
    fun s => {(false, (phases s).1), (true, (phases s).2)}

/-- Safety: never both critical. -/
example : Holds lock 0 (ag (neg ((atom (false, critical)).conj (.atom (true, critical))))) := by
  decide +kernel

/-- A waiting process can always become critical. -/
example : Holds lock 0
    (ag (.imp (.atom (false, waiting)) (ef (.atom (false, critical))))) := by decide +kernel

/-- But it may starve: the lock may be given to the other process again and again. -/
example : ¬ Holds lock 0
    (ag (.imp (.atom (false, waiting)) (af (.atom (false, critical))))) := by decide +kernel

/-! ### `AG EF` and `AF AG` -/

/-- State 0 without `p`, state 1 with `p`; one can move between them freely. -/
abbrev free : TransitionSystem (Fin 2) Unit :=
  .ofSuccessors ![{0, 1}, {0, 1}] (by decide) ![∅, {()}]

/-- The only atom. -/
abbrev p : Formula Unit := .atom ()

/-- `AG EF p` ("one can always return to `p`") does not entail `AF AG p`. The converse entailment is
`af_ag_entails_ag_ef`. -/
example : Holds free 0 p.ef.ag ∧ ¬ Holds free 0 p.ag.af := by decide

/-! ### The difference between CTL and linear time -/

/-- The textbook system: `p` holds at 0 and 2 but not at 1, one can stay at 0 or go to 1, from 1 one
goes to 2, and one stays at 2. -/
abbrev detour : TransitionSystem (Fin 3) Unit :=
  .ofSuccessors ![{0, 1}, {2}, {2}] (by decide) ![{()}, ∅, {()}]

/-- On every path `p` holds from some time on, and yet `AF AG p` is false: on the path that stays at
0, the step to 1 always remains possible. -/
example : traces detour 0 ⊆ almostAlways () ∧ ¬ Holds detour 0 p.ag.af := by
  refine ⟨traces_subset_iff.mpr fun π hπ => ?_, by decide⟩
  have hstep : ∀ n, π (n + 1) ∈ (![{0, 1}, {2}, {2}] : Fin 3 → Finset (Fin 3)) (π n) := hπ.2
  have hnext : ∀ x y : Fin 3, y ∈ (![{0, 1}, {2}, {2}] : Fin 3 → Finset (Fin 3)) x →
      (x ≠ 0 → y = 2) ∧ (x = 0 → y ≠ 2) := by decide
  have hlab : ∀ x : Fin 3, x ≠ 1 → () ∈ detour.label x := by decide
  by_cases h : ∃ n, π n = 1
  · obtain ⟨n, hn⟩ := h
    refine ⟨n + 1, fun k hk => hlab _ ?_⟩
    have : π k = 2 := by
      induction k, hk using Nat.le_induction with
      | base => exact (hnext _ _ (hstep n)).1 (by simp [hn])
      | succ k _ ih => exact (hnext _ _ (hstep k)).1 (by simp [ih])
    simp [this]
  · exact ⟨0, fun k _ => hlab _ fun hk => h ⟨k, hk⟩⟩

/-! ### Bisimulation -/

/-- One state with `p` and a loop. -/
abbrev loop : TransitionSystem (Fin 1) Unit := .ofSuccessors ![{0}] (by decide) ![{()}]

/-- Two states with `p` that alternate. -/
abbrev swap : TransitionSystem (Fin 2) Unit :=
  .ofSuccessors ![{1}, {0}] (by decide) ![{()}, {()}]

/-- Unrolling a loop does not change the CTL formulas that are true. -/
example (φ : Formula Unit) : Holds loop 0 φ ↔ Holds swap 0 φ := by
  have h : IsBisimulation loop swap fun _ _ => True := by
    refine ⟨fun {s t} _ => ?_, fun {s t s'} _ _ => ?_, fun {s t t'} _ _ => ?_⟩
    · match s, t with
      | 0, 0 => rfl
      | 0, 1 => rfl
    · exact (swap.serial t).imp fun _ h => ⟨h, trivial⟩
    · exact (loop.serial s).imp fun _ h => ⟨h, trivial⟩
  exact h.holds_iff trivial φ

/-- The states 0 and 2 of `detour` are told apart by `EF ¬p`, so they are not
bisimilar, although both satisfy `p`. -/
example : ¬ Bisimilar detour detour 0 2 := fun h =>
  absurd (h.holds_iff p.neg.ef) (by decide)

end ComputationTreeLogicTest
