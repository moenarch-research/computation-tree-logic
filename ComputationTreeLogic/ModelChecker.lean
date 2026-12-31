/-
Copyright (c) 2026 Moritz Brantner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Moritz Brantner
-/
module

public import ComputationTreeLogic.Fixpoint
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Data.Finset.Insert
public import Mathlib.Data.Fintype.Basic
public import Mathlib.Data.Fintype.Card

/-!
# A model checker for finite systems

For a system with finitely many states and a decidable step relation, `check` computes the set of
states at which a formula is true. It works from the inside out and computes the fixed points by
iteration. As many rounds as there are states are enough. `check` is proved correct, so `decide`
settles the truth of a formula at a state of a concrete system.

The procedure is written to be simple and to run in the kernel. No statement is made about its
running time.

## Main definitions

* `ComputationTreeLogic.check`: the set of states at which a formula is true.
* `ComputationTreeLogic.TransitionSystem.ofSuccessors`: a system given by finite sets of
  successors and labels, for which all the needed instances are found.

## Main statements

* `ComputationTreeLogic.mem_check`: the model checker is correct.
* `ComputationTreeLogic.decidableHolds`: the resulting `Decidable` instance.
* `ComputationTreeLogic.coe_iterate_card_empty`, `ComputationTreeLogic.coe_iterate_card_univ`: on a
  finite type, least and greatest fixed points are reached after as many rounds as there are
  elements.

## References

* E. M. Clarke, E. A. Emerson and A. P. Sistla, *Automatic verification of finite-state concurrent
  systems using temporal logic specifications*, ACM TOPLAS 8, 1986
* C. Baier and J.-P. Katoen, *Principles of Model Checking*, 2008, section 6.4
-/

@[expose] public section

namespace ComputationTreeLogic

/-! ### Fixed points by iteration -/

section Iterate

variable {α : Type*} [Fintype α] {f : Finset α → Finset α} {g : Set α →o Set α}

/-- If `f` computes `g`, iterating `f` from `∅` as often as `α` has elements gives the least fixed
point of `g`. -/
theorem coe_iterate_card_empty (hfg : ∀ X, (f X : Set α) = g X) :
    ((f^[Fintype.card α] ∅ : Finset α) : Set α) = g.lfp := by
  have hmono : Monotone f := fun X Y h => by
    rw [← Finset.coe_subset, hfg, hfg]; exact g.monotone (Finset.coe_subset.mpr h)
  have hsub : ∀ n, f^[n] ∅ ⊆ f (f^[n] ∅) := fun n => by
    induction n with
    | zero => exact Finset.empty_subset _
    | succ n ih => rw [Function.iterate_succ_apply']; exact hmono ih
  have hgrow : ∀ n, f (f^[n] ∅) = f^[n] ∅ ∨ n ≤ (f^[n] ∅).card := fun n => by
    induction n with
    | zero => exact .inr (Nat.zero_le _)
    | succ n ih =>
      rw [Function.iterate_succ_apply']
      by_cases h : f (f^[n] ∅) = f^[n] ∅
      · exact .inl (congrArg f h)
      · have := Finset.card_lt_card ((hsub n).ssubset_of_ne (Ne.symm h))
        exact .inr (by have := ih.resolve_left h; omega)
  have hfix : f (f^[Fintype.card α] ∅) = f^[Fintype.card α] ∅ := by
    refine (hgrow _).elim id fun h => ?_
    have huniv := Finset.eq_univ_of_card _ (le_antisymm (Finset.card_le_univ _) h)
    exact Finset.Subset.antisymm (huniv ▸ Finset.subset_univ _) (hsub _)
  refine Set.Subset.antisymm ?_ (g.lfp_le_fixed (by rw [← hfg, hfix]))
  have hle : ∀ n, ((f^[n] ∅ : Finset α) : Set α) ⊆ g.lfp := fun n => by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Function.iterate_succ_apply', hfg]
      exact (g.monotone ih).trans g.map_lfp.le
  exact hle _

/-- If `f` computes `g`, iterating `f` from the full set as often as `α` has elements gives the
greatest fixed point of `g`. -/
theorem coe_iterate_card_univ (hfg : ∀ X, (f X : Set α) = g X) :
    ((f^[Fintype.card α] Finset.univ : Finset α) : Set α) = g.gfp := by
  have hmono : Monotone f := fun X Y h => by
    rw [← Finset.coe_subset, hfg, hfg]; exact g.monotone (Finset.coe_subset.mpr h)
  have hsub : ∀ n, f (f^[n] Finset.univ) ⊆ f^[n] Finset.univ := fun n => by
    induction n with
    | zero => exact Finset.subset_univ _
    | succ n ih => rw [Function.iterate_succ_apply']; exact hmono ih
  have hshrink : ∀ n, f (f^[n] Finset.univ) = f^[n] Finset.univ ∨
      (f^[n] Finset.univ).card + n ≤ Fintype.card α := fun n => by
    induction n with
    | zero => exact .inr (Finset.card_le_univ _)
    | succ n ih =>
      rw [Function.iterate_succ_apply']
      by_cases h : f (f^[n] Finset.univ) = f^[n] Finset.univ
      · exact .inl (congrArg f h)
      · have := Finset.card_lt_card ((hsub n).ssubset_of_ne h)
        exact .inr (by have := ih.resolve_left h; omega)
  have hfix : f (f^[Fintype.card α] Finset.univ) = f^[Fintype.card α] Finset.univ := by
    refine (hshrink _).elim id fun h => ?_
    have hempty := Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero (by omega :
      (f^[Fintype.card α] Finset.univ).card ≤ 0))
    exact Finset.Subset.antisymm (hsub _) (hempty ▸ Finset.empty_subset _)
  refine Set.Subset.antisymm (g.le_gfp (by rw [← hfg, hfix])) ?_
  have hle : ∀ n, g.gfp ⊆ ((f^[n] Finset.univ : Finset α) : Set α) := fun n => by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Function.iterate_succ_apply', hfg]
      exact g.map_gfp.ge.trans (g.monotone ih)
  exact hle _

end Iterate

/-! ### The model checker -/

open Formula

variable {State Atom : Type*} [Fintype State] [DecidableEq State]
variable (M : TransitionSystem State Atom) [DecidableRel M.step]

/-- The finite set of the states with a successor in `A`. -/
def TransitionSystem.preSomeFinset (A : Finset State) : Finset State :=
  Finset.univ.filter fun s => ∃ t ∈ A, M.step s t

omit [DecidableEq State] in
theorem TransitionSystem.coe_preSomeFinset (A : Finset State) :
    (M.preSomeFinset A : Set State) = M.preSome A := by
  ext s
  simp [preSomeFinset, and_comm]

variable [∀ s a, Decidable (a ∈ M.label s)]

/-- The model checker: the finite set of the states at which a formula is true. -/
def check : Formula Atom → Finset State
  | .atom a => Finset.univ.filter fun s => a ∈ M.label s
  | .falsum => ∅
  | .imp φ ψ => (check φ)ᶜ ∪ check ψ
  | .ex φ => M.preSomeFinset (check φ)
  | .eg φ =>
    let A := check φ
    (fun X => A ∩ M.preSomeFinset X)^[Fintype.card State] Finset.univ
  | .eu φ ψ =>
    let A := check φ
    let B := check ψ
    (fun X => B ∪ (A ∩ M.preSomeFinset X))^[Fintype.card State] ∅

/-- The model checker computes the set of the states at which the formula is true. -/
theorem coe_check (φ : Formula Atom) : (check M φ : Set State) = sat M φ := by
  induction φ with
  | atom a => ext s; simp [check]
  | falsum => ext s; simp [check]
  | imp φ ψ ihφ ihψ =>
    ext s
    simp only [check, Finset.coe_union, Finset.coe_compl, ihφ, ihψ, Set.mem_union,
      Set.mem_compl_iff, mem_sat, holds_imp]
    tauto
  | ex φ ih => rw [check, M.coe_preSomeFinset, ih]; rfl
  | eg φ ih =>
    rw [check, sat_eg]
    refine coe_iterate_card_univ fun X => ?_
    rw [Finset.coe_inter, M.coe_preSomeFinset, ih]
    rfl
  | eu φ ψ ihφ ihψ =>
    rw [check, sat_eu]
    refine coe_iterate_card_empty fun X => ?_
    rw [Finset.coe_union, Finset.coe_inter, M.coe_preSomeFinset, ihφ, ihψ]
    rfl

/-- The model checker is correct. -/
theorem mem_check {φ : Formula Atom} {s : State} : s ∈ check M φ ↔ Holds M s φ := by
  rw [← Finset.mem_coe, coe_check, mem_sat]

/-- Truth at a state of a finite system is decidable. -/
instance decidableHolds (s : State) (φ : Formula Atom) : Decidable (Holds M s φ) :=
  decidable_of_iff _ (mem_check M)

/-! ### Systems given by lists of successors -/

/-- The system in which the successors and the labels of each state are given as finite sets. If a
concrete system is introduced with `abbrev`, as in
`abbrev M : TransitionSystem (Fin 2) Unit := .ofSuccessors ![{1}, {0, 1}] (by decide) ![∅, {()}]`,
then `decide` can evaluate formulas on it. -/
def TransitionSystem.ofSuccessors {State Atom : Type*} (next : State → Finset State)
    (nonempty : ∀ s, (next s).Nonempty) (label : State → Finset Atom) :
    TransitionSystem State Atom where
  step s t := t ∈ next s
  serial := nonempty
  label s := label s

instance {State Atom : Type*} [DecidableEq State] {next : State → Finset State}
    {nonempty : ∀ s, (next s).Nonempty} {label : State → Finset Atom} :
    DecidableRel (TransitionSystem.ofSuccessors next nonempty label).step :=
  fun s t => inferInstanceAs (Decidable (t ∈ next s))

instance {State Atom : Type*} [DecidableEq Atom] {next : State → Finset State}
    {nonempty : ∀ s, (next s).Nonempty} {label : State → Finset Atom} (s : State) (a : Atom) :
    Decidable (a ∈ (TransitionSystem.ofSuccessors next nonempty label).label s) :=
  inferInstanceAs (Decidable (a ∈ label s))

end ComputationTreeLogic
