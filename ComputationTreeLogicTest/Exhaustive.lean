/-
Copyright (c) 2026 Moritz Brantner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Moritz Brantner
-/
import ComputationTreeLogic

/-! Exhaustive runs of the model checker: all serial systems with two states and one atom, and small
formulas.

The kernel checks the examples. The larger runs use `#guard`, which only evaluates them: they are
tests, not proofs. -/

namespace ComputationTreeLogicTest.Exhaustive

open ComputationTreeLogic Formula TransitionSystem

/-- The nonempty sets of successors in a system with two states. -/
def successors : List (Finset Bool) := [{false}, {true}, {false, true}]

/-- The two possible labels. -/
def labels : List (Finset Unit) := [∅, {()}]

/-- The system with the given successors and labels; an empty set of successors is replaced by a
loop. -/
abbrev system (a b : Finset Bool) (l m : Finset Unit) : TransitionSystem Bool Unit :=
  .ofSuccessors
    (fun s => if (cond s b a).Nonempty then cond s b a else {s})
    (fun s => by
      by_cases h : (cond s b a).Nonempty
      · rwa [ite_eq_left h]
      · rw [ite_eq_right h]; exact Finset.singleton_nonempty s)
    (fun s => cond s m l)

/-- A computed test holds at both states of all 36 systems. -/
def everywhere (f : (M : TransitionSystem Bool Unit) → [DecidableRel M.step] →
    [∀ s a, Decidable (a ∈ M.label s)] → Bool → Bool) : Bool :=
  successors.all fun a => successors.all fun b => labels.all fun l => labels.all fun m =>
    f (system a b l m) false && f (system a b l m) true

/-- The formulas are true at the same states of all 36 systems. -/
def agree (φ ψ : Formula Unit) : Bool :=
  everywhere fun M _ _ s => decide (Holds M s φ) == decide (Holds M s ψ)

/-- Wherever `φ` is true, `ψ` is. -/
def implies (φ ψ : Formula Unit) : Bool :=
  everywhere fun M _ _ s => !decide (Holds M s φ) || decide (Holds M s ψ)

/-- All formulas over one atom whose connectives are nested at most `n` deep. -/
def formulas : ℕ → List (Formula Unit)
  | 0 => [.atom (), .falsum]
  | n + 1 => let s := formulas n
    s ++ s.map .ex ++ s.map .eg ++ s.flatMap (fun φ => s.map (.imp φ)) ++
      s.flatMap fun φ => s.map (.eu φ)

/-- The only atom. -/
abbrev p : Formula Unit := .atom ()

/-! ### Agreement with the semantics computed in another way -/

/-- In a system with two states, `E(φ U ψ)` is settled after one step and `EG φ` by a state with
`φ` that has a successor with `φ`, in which one can go on. This recomputes the operators without
fixed points. -/
def direct (M : TransitionSystem Bool Unit) [DecidableRel M.step]
    [∀ s a, Decidable (a ∈ M.label s)] : Formula Unit → Bool → Bool
  | .atom a, s => decide (a ∈ M.label s)
  | .falsum, _ => false
  | .imp φ ψ, s => !direct M φ s || direct M ψ s
  | .ex φ, s => [false, true].any fun t => decide (M.step s t) && direct M φ t
  | .eu φ ψ, s => direct M ψ s || direct M φ s && decide (M.step s !s) && direct M ψ !s
  | .eg φ, s => direct M φ s && (decide (M.step s s) || decide (M.step s !s) && direct M φ !s)

example : ((formulas 1).all fun φ => everywhere fun M _ _ s =>
    decide (Holds M s φ) == direct M φ s) = true := by decide +kernel

#guard (formulas 2).length = 434

#guard (formulas 2).all fun φ => everywhere fun M _ _ s => decide (Holds M s φ) == direct M φ s

/-! ### Laws and failures -/

/-- Dualities and expansion laws for `p`. -/
example : (agree p.af (disj p p.af.ax) && agree p.ag (conj p p.ag.ax) &&
    agree p.ef (disj p (.ex p.ef)) && agree (.eg p) (conj p (.ex (.eg p))) &&
    agree p.ag.neg p.neg.ef && agree p.af.neg (.eg p.neg) &&
    agree (verum.au p) p.af) = true := by decide +kernel

#guard (formulas 1).all fun φ => (formulas 1).all fun ψ =>
  agree (φ.au ψ) (ψ.disj (φ.conj (φ.au ψ).ax)) && implies (φ.au ψ) (.eu φ ψ)

/-- `AF AG p` entails `AG EF p` on all systems, and the converse fails on some. -/
example : implies p.ag.af p.ef.ag = true ∧ implies p.ef.ag p.ag.af = false := by decide +kernel

/-- `EF AG`, `AG EF`, `AF AG` and `AG AF` are pairwise different. -/
example : (agree p.ag.ef p.ef.ag || agree p.ag.ef p.ag.af || agree p.ag.ef p.af.ag ||
    agree p.ef.ag p.ag.af || agree p.ef.ag p.af.ag || agree p.ag.af p.af.ag) = false := by
  decide +kernel

end ComputationTreeLogicTest.Exhaustive
