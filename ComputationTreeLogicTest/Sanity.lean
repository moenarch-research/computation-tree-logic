/-
Copyright (c) 2026 Moritz Brantner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Moritz Brantner
-/
import ComputationTreeLogic

/-! The definitions mean what they should: positive and negative instances of the operators, the
entailments that fail, and the need for the hypotheses. -/

namespace ComputationTreeLogicTest.Sanity

open ComputationTreeLogic Formula TransitionSystem

/-- A fork: from 0 to 1 (where `0` holds) or to 2 (where `1` holds), and there for ever. -/
abbrev fork : TransitionSystem (Fin 3) (Fin 2) :=
  .ofSuccessors ![{1, 2}, {1}, {2}] (by decide) ![∅, {0}, {1}]

/-- The atom that holds at 1. -/
abbrev p : Formula (Fin 2) := .atom 0

/-- The atom that holds at 2. -/
abbrev q : Formula (Fin 2) := .atom 1

/-- A counterexample at the state 0 of the fork refutes an entailment. -/
theorem not_entails {φ ψ : Formula (Fin 2)} (h : Holds fork 0 φ ∧ ¬ Holds fork 0 ψ) :
    ¬ Entails.{0} φ ψ :=
  fun hφψ => h.2 (hφψ _ _ _ h.1)

/-! ### Operators on the fork -/

example : Holds fork 0 (.ex p) ∧ ¬ Holds fork 0 p.ax := by decide

example : Holds fork 0 p.ef ∧ ¬ Holds fork 0 p.af := by decide

example : Holds fork 0 (.eg q.neg) ∧ ¬ Holds fork 0 q.neg.ag := by decide

example : Holds fork 0 (.eu p.neg p) ∧ ¬ Holds fork 0 (p.neg.au p) := by decide

example : Holds fork 0 (p.neg.conj q.neg |>.au (p.disj q)) := by decide

/-- "Until" holds at once where its goal holds. -/
example : Holds fork 1 (.eu .falsum p) ∧ Holds fork 1 (au .falsum p) := by decide

/-! ### What does not follow -/

/-- `EF` does not distribute over conjunction. -/
example : ¬ Entails.{0} (conj p.ef q.ef) (p.conj q).ef := not_entails (by decide)

/-- `AF` does not distribute over disjunction, although `EF` does. -/
example : ¬ Entails.{0} (p.disj q).af (disj p.af q.af) := not_entails (by decide)

/-- `EX` does not distribute over conjunction, unlike "next" in linear time. -/
example : ¬ Entails.{0} (conj (.ex p) (.ex q)) (.ex (p.conj q)) := not_entails (by decide)

/-- `¬EX p` and `EX ¬p` differ: there can be several successors. -/
example : ¬ Entails.{0} (.ex p.neg) (neg (.ex p)) := not_entails (by decide)

/-- `EF AG p` does not entail `AF AG p`. -/
example : ¬ Entails.{0} p.ag.ef p.ag.af := not_entails (by decide)

/-- `EF AG p` does not entail `AG EF p`. -/
example : ¬ Entails.{0} p.ag.ef p.ef.ag := not_entails (by decide)

/-! ### Equivalence -/

/-- Equivalence is entailment in both directions. -/
theorem equivalent_iff_entails {φ ψ : Formula (Fin 2)} :
    Equivalent.{0} φ ψ ↔ Entails.{0} φ ψ ∧ Entails.{0} ψ φ :=
  ⟨fun h => ⟨fun S M s => (h S M s).mp, fun S M s => (h S M s).mpr⟩,
    fun h S M s => ⟨h.1 S M s, h.2 S M s⟩⟩

/-- `AX AG p` and `AG AX p` are equivalent: both speak of the states that are reached in at least
one step. Different formulas can be equivalent. -/
example : Equivalent.{0} p.ag.ax p.ax.ag ∧ p.ag.ax ≠ p.ax.ag := by
  refine ⟨fun S M s => ?_, by decide⟩
  simp only [holds_ax, holds_ag_iff_reachable]
  constructor
  · intro h t hst u htu
    obtain ⟨v, hsv, hvu⟩ := Relation.TransGen.head'_iff.mp (Relation.TransGen.tail' hst htu)
    exact h v hsv u hvu
  · intro h t hst u htu
    obtain ⟨v, hsv, hvu⟩ := Relation.TransGen.tail'_iff.mp (Relation.TransGen.head' hst htu)
    exact h v hsv u hvu

/-- `EF p` is not equivalent to `AF p`, although it follows from it: one direction is not enough. -/
example : Entails.{0} p.af p.ef ∧ ¬ Equivalent.{0} p.af p.ef :=
  ⟨af_entails_ef p, fun h => absurd (equivalent_iff_entails.mp h).2 (not_entails (by decide))⟩

/-- Falsity is equivalent to `EX ⊥`, and `EX ⊤` is equivalent to truth, since every state has a
successor. -/
example : Equivalent.{0} (.ex .falsum) (.falsum : Formula (Fin 2)) ∧
    Equivalent.{0} (.ex verum) (verum : Formula (Fin 2)) :=
  ⟨fun _ _ _ => ⟨fun ⟨_, _, h⟩ => h, False.elim⟩,
    fun _ M s => ⟨fun _ => holds_verum, fun _ => (M.serial s).imp fun _ h => ⟨h, holds_verum⟩⟩⟩

/-! ### Fixed points -/

/-- The least and the greatest fixed point of the expansion law of `EF` differ: every state has a
successor, so the set of all states is always a fixed point, even if the goal is never true. -/
example : (stepEF fork ∅).lfp = ∅ ∧ (stepEF fork ∅).gfp = Set.univ := by
  constructor
  · refine Set.subset_empty_iff.mp (OrderHom.lfp_le _ fun s hs => ?_)
    simp at hs
  · refine Set.univ_subset_iff.mp (OrderHom.le_gfp _ fun s _ => ?_)
    obtain ⟨t, ht⟩ := fork.serial s
    exact .inr ⟨t, ht, trivial⟩

/-- One application of each expansion law at the state 0 of the fork, which has a successor in `{1}`
and one outside. The laws with "some" and with "all" differ there. -/
example : 0 ∈ stepEU fork Set.univ ∅ {1} ∧ 0 ∉ stepAU fork Set.univ ∅ {1} ∧
    0 ∉ stepEU fork ∅ ∅ {1} ∧ 0 ∈ stepAU fork ∅ {0} ∅ ∧
    0 ∈ stepEF fork ∅ {1} ∧ 0 ∉ stepAF fork ∅ {1} ∧ 0 ∈ stepAF fork ∅ {1, 2} ∧
    0 ∈ stepEG fork Set.univ {1} ∧ 0 ∉ stepAG fork Set.univ {1} ∧ 0 ∉ stepEG fork ∅ {1} := by
  simp only [mem_stepEU, mem_stepAU, mem_stepEF, mem_stepAF, mem_stepEG, mem_stepAG]
  simp only [Set.mem_univ, Set.mem_empty_iff_false, Set.mem_insert_iff, Set.mem_singleton_iff]
  decide

/-- The states at which a formula is true, computed by the model checker. -/
theorem sat_fork {φ : Formula (Fin 2)} (S : Finset (Fin 3)) (h : check fork φ = S) :
    sat fork φ = S := by
  rw [← coe_check, h]

/-- The fixed points on the fork. `p` is inevitable at 1 only and reachable from 0 as well; `¬q` can
be kept up from 0 and must be kept up from 1. -/
example : (stepAF fork (sat fork p)).lfp = ({1} : Finset (Fin 3)) ∧
    (stepEF fork (sat fork p)).lfp = ({0, 1} : Finset (Fin 3)) ∧
    (stepEG fork (sat fork q.neg)).gfp = ({0, 1} : Finset (Fin 3)) ∧
    (stepAG fork (sat fork q.neg)).gfp = ({1} : Finset (Fin 3)) := by
  rw [← sat_af, ← sat_ef, ← sat_eg, ← sat_ag]
  refine ⟨?_, ?_, ?_, ?_⟩ <;> exact sat_fork _ (by decide)

/-- With a guard: from 0 every path stays outside `p` and `q` until it reaches one of them, and some
path does so until `p`. Without a guard only the goal itself remains. -/
example : (stepAU fork (sat fork (p.neg.conj q.neg)) (sat fork (p.disj q))).lfp =
      ((Finset.univ : Finset (Fin 3)) : Set (Fin 3)) ∧
    (stepEU fork (sat fork p.neg) (sat fork p)).lfp = ({0, 1} : Finset (Fin 3)) ∧
    (stepAU fork (sat fork p.neg) (sat fork p)).lfp = ({1} : Finset (Fin 3)) ∧
    (stepEU fork (sat fork .falsum) (sat fork p)).lfp = ({1} : Finset (Fin 3)) := by
  rw [← sat_au, ← sat_eu, ← sat_au, ← sat_eu]
  refine ⟨?_, ?_, ?_, ?_⟩ <;> exact sat_fork _ (by decide)

/-- As many rounds as there are states can be necessary: in a line of three states, the goal at the
end reaches the beginning only in the third round. -/
abbrev line : TransitionSystem (Fin 3) Unit :=
  .ofSuccessors ![{1}, {2}, {2}] (by decide) ![∅, ∅, {()}]

example : let f := fun X => ({2} : Finset (Fin 3)) ∪ line.preSomeFinset X
    0 ∉ f^[2] ∅ ∧ 0 ∈ f^[3] ∅ := by decide

/-! ### Bisimulation -/

/-- On a finite system the hypotheses of `bisimilar_iff_forall_holds_iff` hold, and the states 1 and
2 of the fork differ by an atom. -/
example : (Bisimilar fork fork 1 2 ↔ ∀ φ, Holds fork 1 φ ↔ Holds fork 2 φ) ∧
    ¬ Bisimilar fork fork 1 2 :=
  ⟨bisimilar_iff_forall_holds_iff (fun _ => Set.toFinite _) (fun _ => Set.toFinite _),
    fun h => absurd (h.holds_iff p) (by decide)⟩

/-! ### Infinite systems -/

/-- Counting: from `n` to `n + 1`, with the number itself as the label. -/
def count : TransitionSystem ℕ ℕ := ⟨fun n m => m = n + 1, fun n => ⟨n + 1, rfl⟩, fun n => {n}⟩

/-- The semantics is not restricted to finite systems. -/
example : Holds count 3 (af (.atom 5)) ∧ ¬ Holds count 3 (ef (.atom 2)) := by
  have hpath : ∀ π ∈ count.paths 3, ∀ n, π n = 3 + n := fun π hπ n => by
    induction n with
    | zero => exact hπ.1
    | succ n ih => rw [show π (n + 1) = π n + 1 from hπ.2 n, ih, Nat.add_assoc]
  constructor
  · exact holds_af.mpr fun π hπ => ⟨2, by simp [count, hpath π hπ]⟩
  · intro h
    obtain ⟨π, hπ, n, hn⟩ := holds_ef.mp h
    rw [holds_atom, hpath π hπ n] at hn
    exact absurd (show 2 = 3 + n from hn) (by omega)

/-! ### Linear time -/

/-- The property that CTL cannot express is satisfied by one system and violated by another. -/
example : traces fork 1 ⊆ almostAlways 0 ∧ ¬ traces fork 0 ⊆ almostAlways 0 := by
  constructor
  · exact traces_subset_almostAlways_of_holds_af_ag (by decide)
  · intro h
    obtain ⟨n, hn⟩ := traces_subset_iff.mp h (fun | 0 => 0 | _ + 1 => 2)
      ⟨rfl, fun
        | 0 => (by decide : fork.step 0 2)
        | _ + 1 => (by decide : fork.step 2 2)⟩
    exact absurd (hn (n + 1) n.le_succ) (by decide : (0 : Fin 2) ∉ fork.label 2)

/-- `AG AF p` ("infinitely often `p` on every path") entails `AG EF p`. -/
example : Entails.{0} p.af.ag p.ef.ag := fun _ _ _ h => holds_ag_iff_reachable.mpr fun t ht =>
  af_entails_ef p _ _ t (holds_ag_iff_reachable.mp h t ht)

/-- The converse fails. -/
example : ∃ (M : TransitionSystem Bool Unit) (s : Bool),
    Holds M s (ef (.atom ())).ag ∧ ¬ Holds M s (af (.atom ())).ag := by
  refine ⟨⟨fun _ _ => True, fun s => ⟨s, trivial⟩, fun s => {_u | s = true}⟩, false,
    holds_ag_iff_reachable.mpr fun t _ => holds_ef_iff_reachable.mpr ⟨true, .single trivial, rfl⟩,
    fun h => ?_⟩
  obtain ⟨n, hn⟩ := holds_af.mp (holds_ag_iff_reachable.mp h false .refl) (fun _ => false)
    ⟨rfl, fun _ => trivial⟩
  exact absurd (show false = true from hn) (by decide)

/-! ### The ladder -/

instance (N : ℕ) : DecidableRel (ladder (0 : Fin 2) N).step
  | (true, i), (true, j) => inferInstanceAs (Decidable (i = j))
  | (true, i), (false, j) => inferInstanceAs (Decidable (j < i ∨ (i = Fin.last N ∧ j = Fin.last N)))
  | (false, i), (true, j) => inferInstanceAs (Decidable (j ≤ i))
  | (false, _), (false, _) => inferInstanceAs (Decidable False)

instance (N : ℕ) (s : LadderState N) (a : Fin 2) : Decidable (a ∈ (ladder (0 : Fin 2) N).label s) :=
  inferInstanceAs (Decidable (a = 0 ∧ s.1 = true))

/-- `AF AG p` is true at the bottom of the ladder only, although every path from `s 1` satisfies
`F G p`. So this formula tells `s 0` from `s 1`, but not `s 1` from the top. -/
example : Holds (ladder (0 : Fin 2) 2) (true, 0) p.ag.af ∧
    ¬ Holds (ladder (0 : Fin 2) 2) (true, 1) p.ag.af ∧
    ¬ Holds (ladder (0 : Fin 2) 2) (true, 2) p.ag.af := by decide +kernel

/-- The nesting depth counts temporal operators and takes the greater side of an implication. -/
example : Ladder.depth p.ag.af = 2 ∧ Ladder.depth (.imp p.ag.af (.ex p)) = 2 ∧
    Ladder.depth (.eu (.eg p) (.ex (.ex p))) = 3 ∧ Ladder.depth (p.conj q) = 0 := by decide

/-- `AF AG p` depends on the index if the index 0 is admitted, and not from 1 on. The depth 2 is a
bound that need not be reached. The atom itself is stable from 0 on. -/
example : ¬ Ladder.StableFrom (0 : Fin 2) 2 p.ag.af 0 ∧ Ladder.StableFrom (0 : Fin 2) 2 p.ag.af 1 ∧
    Ladder.StableFrom (0 : Fin 2) 2 p 0 := by
  unfold Ladder.StableFrom
  refine ⟨?_, ?_, ?_⟩ <;> decide +kernel

end ComputationTreeLogicTest.Sanity
