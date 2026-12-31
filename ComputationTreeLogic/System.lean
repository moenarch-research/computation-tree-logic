/-
Copyright (c) 2026 Moritz Brantner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Moritz Brantner
-/
module

public import Mathlib.Data.Set.Basic
public import Mathlib.Data.Set.Operations
public import Mathlib.Logic.Function.Iterate
public import Mathlib.Logic.Relation

/-!
# Transition systems and paths

A transition system has states, a serial step relation, and a label for every state: the set of
atoms that are true there. Serial means that every state has a successor, so that every state
begins an infinite path. The states need not be finite in number, and a state may have infinitely
many successors.

## Main definitions

* `ComputationTreeLogic.TransitionSystem`.
* `ComputationTreeLogic.TransitionSystem.paths`: the infinite paths from a state.
* `ComputationTreeLogic.TransitionSystem.preSome`, `ComputationTreeLogic.TransitionSystem.preAll`:
  the states with some, or with only, successors in a set.

## Main statements

* `ComputationTreeLogic.TransitionSystem.exists_path_of_invariant`: if every state of a set has a
  successor in the set, some infinite path stays in it.
* `ComputationTreeLogic.TransitionSystem.reflTransGen_iff_exists_path`: a state is reachable if and
  only if it lies on an infinite path.

## References

* C. Baier and J.-P. Katoen, *Principles of Model Checking*, 2008, chapters 2 and 6
-/

@[expose] public section

namespace ComputationTreeLogic

/-- A transition system, also called a Kripke structure: a serial step relation on labelled
states. -/
structure TransitionSystem (State Atom : Type*) where
  /-- The step relation. -/
  step : State → State → Prop
  /-- Every state has a successor. -/
  serial : ∀ s, ∃ t, step s t
  /-- The atoms that are true at a state. -/
  label : State → Set Atom

namespace TransitionSystem

variable {State Atom : Type*} (M : TransitionSystem State Atom)

/-- The infinite paths that begin at `s`. -/
def paths (s : State) : Set (ℕ → State) := {π | π 0 = s ∧ ∀ n, M.step (π n) (π (n + 1))}

/-- The states with at least one successor in `A`. -/
def preSome (A : Set State) : Set State := {s | ∃ t, M.step s t ∧ t ∈ A}

/-- The states all of whose successors are in `A`. -/
def preAll (A : Set State) : Set State := {s | ∀ t, M.step s t → t ∈ A}

variable {M} {s t : State} {A B : Set State} {π : ℕ → State}

@[simp] theorem mem_preSome : s ∈ M.preSome A ↔ ∃ t, M.step s t ∧ t ∈ A := Iff.rfl

@[simp] theorem mem_preAll : s ∈ M.preAll A ↔ ∀ t, M.step s t → t ∈ A := Iff.rfl

theorem preSome_mono (h : A ⊆ B) : M.preSome A ⊆ M.preSome B :=
  fun _ ⟨t, hst, ht⟩ => ⟨t, hst, h ht⟩

theorem preAll_mono (h : A ⊆ B) : M.preAll A ⊆ M.preAll B :=
  fun _ hs t hst => h (hs t hst)

/-- A state has no successor in `A` if and only if all its successors lie outside `A`. -/
theorem compl_preSome : (M.preSome A)ᶜ = M.preAll Aᶜ := by
  ext s; simp

/-- What follows position `n` of a path is a path. -/
theorem suffix_mem_paths (hπ : π ∈ M.paths s) (n : ℕ) : (fun k => π (n + k)) ∈ M.paths (π n) :=
  ⟨rfl, fun k => hπ.2 (n + k)⟩

/-- A step followed by a path is a path. -/
theorem cons_mem_paths (hst : M.step s t) (hπ : π ∈ M.paths t) :
    (fun | 0 => s | n + 1 => π n : ℕ → State) ∈ M.paths s :=
  ⟨rfl, fun
    | 0 => by simpa [hπ.1] using hst
    | n + 1 => hπ.2 n⟩

/-- If every state of `A` has a successor in `A`, an infinite path from any state of `A` stays in
`A`. -/
theorem exists_path_of_invariant (hs : s ∈ A) (hA : ∀ x ∈ A, ∃ y, M.step x y ∧ y ∈ A) :
    ∃ π ∈ M.paths s, ∀ n, π n ∈ A := by
  choose! next hstep hnext using hA
  have hmem : ∀ n, next^[n] s ∈ A := fun n => by
    induction n with
    | zero => exact hs
    | succ n ih => rw [Function.iterate_succ_apply']; exact hnext _ ih
  refine ⟨fun n => next^[n] s, ⟨rfl, fun n => ?_⟩, hmem⟩
  dsimp only
  rw [Function.iterate_succ_apply']
  exact hstep _ (hmem n)

/-- Every state begins an infinite path. -/
theorem paths_nonempty (M : TransitionSystem State Atom) (s : State) : (M.paths s).Nonempty :=
  let ⟨π, hπ, _⟩ := M.exists_path_of_invariant (Set.mem_univ s) fun x _ =>
    (M.serial x).imp fun _ h => ⟨h, trivial⟩
  ⟨π, hπ⟩

/-- Every step is the first step of an infinite path. -/
theorem step_iff_exists_path : M.step s t ↔ ∃ π ∈ M.paths s, π 1 = t := by
  constructor
  · intro h
    obtain ⟨π, hπ⟩ := M.paths_nonempty t
    exact ⟨_, cons_mem_paths h hπ, hπ.1⟩
  · rintro ⟨π, hπ, rfl⟩
    simpa [hπ.1] using hπ.2 0

/-- The states on a path are reachable from its beginning. -/
theorem reflTransGen_of_mem_paths (hπ : π ∈ M.paths s) (n : ℕ) :
    Relation.ReflTransGen M.step s (π n) := by
  induction n with
  | zero => rw [hπ.1]
  | succ n ih => exact ih.tail (hπ.2 n)

/-- A state is reachable if and only if it lies on an infinite path. -/
theorem reflTransGen_iff_exists_path :
    Relation.ReflTransGen M.step s t ↔ ∃ π ∈ M.paths s, ∃ n, π n = t := by
  constructor
  · intro h
    induction h using Relation.ReflTransGen.head_induction_on with
    | refl =>
      obtain ⟨π, hπ⟩ := M.paths_nonempty t
      exact ⟨π, hπ, 0, hπ.1⟩
    | head h _ ih =>
      obtain ⟨π, hπ, n, hn⟩ := ih
      exact ⟨_, cons_mem_paths h hπ, n + 1, hn⟩
  · rintro ⟨π, hπ, n, rfl⟩
    exact reflTransGen_of_mem_paths hπ n

end TransitionSystem

end ComputationTreeLogic
