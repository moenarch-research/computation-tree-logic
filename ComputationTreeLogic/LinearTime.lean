/-
Copyright (c) 2026 Moritz Brantner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Moritz Brantner
-/
module

public import ComputationTreeLogic.Formula
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Order.Fin.Basic
public import Mathlib.Order.Minimal
public import Mathlib.Order.WellFounded

/-!
# Branching time and linear time

A linear-time property is a set of traces, and a state has the property when the traces of all its
paths are in the set. Every formula of linear temporal logic gives such a property. This file
compares CTL with linear time in both directions.

* The property "on every path, `a` holds from some time on" (`F G a` in linear temporal logic) is
  not expressible in CTL. In particular `AF AG a` says more.
* The CTL formula `AG EF a` does not express any linear-time property.

For the first statement, the file defines for each `N` a finite system `ladder a N`. It has states
`s 0, …, s N`, where `a` is true, and `t 0, …, t N`, where it is not. From `s i` one can stay at
`s i` or go to `t j` for `j < i`, and from `t i` one can go to `s j` for `j ≤ i`. So `a` fails only
finitely often, except that at the top one can go from `s N` to `t N` and back for ever. A formula
with fewer than `N` nested temporal operators does not see the difference between `s N` and
`s (N - 1)`.

## Main definitions

* `ComputationTreeLogic.traces`: the traces of the paths from a state.
* `ComputationTreeLogic.almostAlways`: the traces in which `a` holds from some time on.

## Main statements

* `ComputationTreeLogic.traces_subset_almostAlways_of_holds_af_ag`: `AF AG a` implies the property.
* `ComputationTreeLogic.not_exists_formula_almostAlways`: no CTL formula expresses it, not even on
  finite systems.
* `ComputationTreeLogic.not_exists_property_ag_ef`: `AG EF a` is not a linear-time property.

## References

* E. A. Emerson and J. Y. Halpern, *"Sometimes" and "not never" revisited: on branching versus
  linear time temporal logic*, Journal of the ACM 33, 1986
* C. Baier and J.-P. Katoen, *Principles of Model Checking*, 2008, section 6.3
-/

@[expose] public section

namespace ComputationTreeLogic

open Formula TransitionSystem

variable {State Atom : Type*}

/-- The traces of `s`: the sequences of labels along the paths from `s`. -/
def traces (M : TransitionSystem State Atom) (s : State) : Set (ℕ → Set Atom) :=
  {σ | ∃ π ∈ M.paths s, ∀ n, σ n = M.label (π n)}

/-- The traces in which `a` holds from some time on: the linear-time property `F G a`. -/
def almostAlways (a : Atom) : Set (ℕ → Set Atom) := {σ | ∃ n, ∀ k, n ≤ k → a ∈ σ k}

variable {M : TransitionSystem State Atom} {s : State} {a : Atom}

/-- All traces of `s` belong to `P` if and only if the labels along every path from `s` do. -/
theorem traces_subset_iff {P : Set (ℕ → Set Atom)} :
    traces M s ⊆ P ↔ ∀ π ∈ M.paths s, (fun n => M.label (π n)) ∈ P := by
  constructor
  · exact fun h π hπ => h ⟨π, hπ, fun _ => rfl⟩
  · rintro h σ ⟨π, hπ, hσ⟩
    exact funext hσ ▸ h π hπ

/-- If `AF AG a` is true at a state, then on every path `a` holds from some time on. -/
theorem traces_subset_almostAlways_of_holds_af_ag (h : Holds M s (ag (.atom a)).af) :
    traces M s ⊆ almostAlways a := by
  refine traces_subset_iff.mpr fun π hπ => ?_
  obtain ⟨n, hn⟩ := holds_af.mp h π hπ
  refine ⟨n, fun k hk => ?_⟩
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hk
  exact holds_ag.mp hn _ (suffix_mem_paths hπ n) k

/-! ### `AG EF a` is not a linear-time property -/

/-- `AG EF a` does not express a linear-time property, already on systems with two states. For
removing steps removes traces, but it can also make `a` unreachable. -/
theorem not_exists_property_ag_ef (a : Atom) :
    ¬ ∃ P : Set (ℕ → Set Atom), ∀ (M : TransitionSystem Bool Atom) (s : Bool),
      Holds M s (ef (.atom a)).ag ↔ traces M s ⊆ P := by
  rintro ⟨P, hP⟩
  -- `a` holds at `true` only; in the first system every step is possible, in the second none
  -- leads to another state
  let label : Bool → Set Atom := fun s => {_b | s = true}
  let M₁ : TransitionSystem Bool Atom := ⟨fun _ _ => True, fun s => ⟨s, trivial⟩, label⟩
  let M₂ : TransitionSystem Bool Atom := ⟨Eq, fun s => ⟨s, rfl⟩, label⟩
  have h₁ : Holds M₁ false (ef (.atom a)).ag := holds_ag_iff_reachable.mpr fun t _ =>
    holds_ef_iff_reachable.mpr ⟨true, .single trivial, rfl⟩
  have hsub : traces M₂ false ⊆ traces M₁ false :=
    fun σ ⟨π, hπ, hσ⟩ => ⟨π, ⟨hπ.1, fun _ => trivial⟩, hσ⟩
  have h₂ := (hP M₂ false).mpr (hsub.trans ((hP M₁ false).mp h₁))
  obtain ⟨t, hreach, ht⟩ := holds_ef_iff_reachable.mp (holds_ag_iff_reachable.mp h₂ false .refl)
  have hstay : ∀ u, Relation.ReflTransGen M₂.step false u → u = false := fun u hu => by
    induction hu with
    | refl => rfl
    | tail _ hbc ih => exact hbc ▸ ih
  rw [hstay t hreach] at ht
  exact absurd (show false = true from ht) (by decide)

/-! ### `F G a` is not expressible in CTL -/

/-- The states of the ladder: `(true, i)` is `s i`, where `a` holds, and `(false, i)` is `t i`. -/
abbrev LadderState (N : ℕ) := Bool × Fin (N + 1)

/-- The step relation of the ladder. -/
def LadderStep (N : ℕ) : LadderState N → LadderState N → Prop
  | (true, i), (true, j) => i = j
  | (true, i), (false, j) => j < i ∨ (i = Fin.last N ∧ j = Fin.last N)
  | (false, i), (true, j) => j ≤ i
  | (false, _), (false, _) => False

/-- The ladder with `2 (N + 1)` states; see the module documentation. -/
def ladder (a : Atom) (N : ℕ) : TransitionSystem (LadderState N) Atom where
  step := LadderStep N
  serial
    | (true, i) => ⟨(true, i), rfl⟩
    | (false, i) => ⟨(true, i), le_refl i⟩
  label s := {b | b = a ∧ s.1 = true}

namespace Ladder

variable {N : ℕ}

/-- The number of nested temporal operators. -/
def depth : Formula Atom → ℕ
  | .atom _ | .falsum => 0
  | .imp φ ψ => max (depth φ) (depth ψ)
  | .ex φ | .eg φ => depth φ + 1
  | .eu φ ψ => max (depth φ) (depth ψ) + 1

/-- From index `d` on, the truth value of `φ` does not depend on the index. -/
def StableFrom (a : Atom) (N : ℕ) (φ : Formula Atom) (d : ℕ) : Prop :=
  ∀ (b : Bool) (i j : Fin (N + 1)), d ≤ i → d ≤ j →
    Holds (ladder a N) (b, i) φ → Holds (ladder a N) (b, j) φ

theorem StableFrom.mono {φ : Formula Atom} {d e : ℕ} (h : StableFrom a N φ d) (hde : d ≤ e) :
    StableFrom a N φ e :=
  fun b i j hi hj => h b i j (hde.trans hi) (hde.trans hj)

theorem StableFrom.ex {φ : Formula Atom} {d : ℕ} (h : StableFrom a N φ d) :
    StableFrom a N (.ex φ) (d + 1) := by
  rintro b i j hi hj ⟨⟨c, k⟩, hstep, hk⟩
  rcases b with _ | _ <;> rcases c with _ | _
  · exact hstep.elim
  · by_cases hkd : (k : ℕ) < d
    · exact ⟨(true, k), show k ≤ j from Fin.le_def.mpr (by omega), hk⟩
    · exact ⟨(true, j), le_refl j, h true k j (by omega) (by omega) hk⟩
  · by_cases hkd : (k : ℕ) < d
    · exact ⟨(false, k), .inl (Fin.lt_def.mpr (by omega)), hk⟩
    · have hdN : d < N + 1 := by omega
      exact ⟨(false, ⟨d, hdN⟩), .inl (Fin.lt_def.mpr (by dsimp only; omega)),
        h false k ⟨d, hdN⟩ (by omega) le_rfl hk⟩
  · obtain rfl : i = k := hstep
    exact ⟨(true, j), rfl, h true i j (by omega) (by omega) hk⟩

/-- At `s i` one can stay, so `EG φ` is `φ` there. -/
theorem holds_eg_true {φ : Formula Atom} {i : Fin (N + 1)} :
    Holds (ladder a N) (true, i) (.eg φ) ↔ Holds (ladder a N) (true, i) φ :=
  ⟨fun h => ((holds_eg_iff_expansion φ).mp h).1,
    fun h => ⟨fun _ => (true, i), ⟨rfl, fun _ => rfl⟩, fun _ => h⟩⟩

theorem StableFrom.eg {φ : Formula Atom} {d : ℕ} (h : StableFrom a N φ d) :
    StableFrom a N (.eg φ) (d + 1) := by
  rintro (_ | _) i j hi hj hG
  · obtain ⟨hφ, ⟨c, k⟩, hstep, hk⟩ := (holds_eg_iff_expansion φ).mp hG
    refine (holds_eg_iff_expansion φ).mpr ⟨h false i j (by omega) (by omega) hφ, ?_⟩
    rcases c with _ | _
    · exact hstep.elim
    · by_cases hkd : (k : ℕ) < d
      · exact ⟨(true, k), show k ≤ j from Fin.le_def.mpr (by omega), hk⟩
      · exact ⟨(true, j), le_refl j,
          holds_eg_true.mpr (h true k j (by omega) (by omega) (holds_eg_true.mp hk))⟩
  · exact holds_eg_true.mpr (h true i j (by omega) (by omega) (holds_eg_true.mp hG))

theorem StableFrom.eu {φ ψ : Formula Atom} {d : ℕ} (hφ : StableFrom a N φ d)
    (hψ : StableFrom a N ψ d) : StableFrom a N (.eu φ ψ) (d + 1) := by
  let E : LadderState N → Prop := fun x => Holds (ladder a N) x (.eu φ ψ)
  have hgoal : ∀ {x}, Holds (ladder a N) x ψ → E x := fun h =>
    (holds_eu_iff_expansion φ ψ).mpr (.inl h)
  have hback : ∀ {x} (y), Holds (ladder a N) x φ → LadderStep N x y → E y → E x := fun y h h' h'' =>
    (holds_eu_iff_expansion φ ψ).mpr (.inr ⟨h, y, h', h''⟩)
  -- what `E(φ U ψ)` at a state with a large index says about the other large indices
  let S : Set (LadderState N) := {x | E x ∧ match x with
    | (true, i) => d + 1 ≤ i → ∀ j : Fin (N + 1), d + 1 ≤ j → E (true, j)
    | (false, i) => d ≤ i → (∀ j : Fin (N + 1), d ≤ j → E (false, j)) ∨
        Holds (ladder a N) (false, i) φ ∧ ∀ j : Fin (N + 1), d + 1 ≤ j → E (true, j)}
  have key : ∀ x, E x → x ∈ S := by
    intro x hx
    refine Holds.eu_induction hx (fun x hx => ⟨hgoal hx, ?_⟩)
      (fun x y hx hxy hy hyS => ⟨hback y hx hxy hy, ?_⟩)
    · rcases x with ⟨_ | _, i⟩
      · exact fun hi => .inl fun j hj => hgoal (hψ false i j hi hj hx)
      · exact fun hi j hj => hgoal (hψ true i j (by omega) (by omega) hx)
    · rcases x with ⟨_ | _, i⟩ <;> rcases y with ⟨_ | _, k⟩
      · exact hxy.elim
      · intro hi
        by_cases hk : d + 1 ≤ k
        · exact .inr ⟨hx, hyS.2 hk⟩
        · exact .inl fun j hj => hback (true, k) (hφ false i j hi hj hx)
            (show k ≤ j from Fin.le_def.mpr (by omega)) hy
      · intro hi j hj
        have hxj := hφ true i j (by omega) (by omega) hx
        by_cases hk : d ≤ k
        · rcases hyS.2 hk with h | h
          · have hdN : d < N + 1 := by omega
            exact hback (false, ⟨d, hdN⟩) hxj (.inl (Fin.lt_def.mpr (by dsimp only; omega)))
              (h ⟨d, hdN⟩ le_rfl)
          · exact h.2 j hj
        · exact hback (false, k) hxj (.inl (Fin.lt_def.mpr (by omega))) hy
      · obtain rfl : i = k := hxy
        exact hyS.2
  rintro (_ | _) i j hi hj h
  · rcases (key _ h).2 (by omega) with h' | h'
    · exact h' j (by omega)
    · exact hback (true, j) (hφ false i j (by omega) (by omega) h'.1) (le_refl j) (h'.2 j hj)
  · exact (key _ h).2 hi j hj

/-- A formula cannot tell apart indices that are at least its nesting depth. -/
theorem stableFrom_depth (a : Atom) (N : ℕ) (φ : Formula Atom) :
    StableFrom a N φ (depth φ) := by
  induction φ with
  | atom b => exact fun _ _ _ _ _ h => h
  | falsum => exact fun _ _ _ _ _ h => h
  | imp φ ψ ihφ ihψ =>
    exact fun b i j hi hj h hφ => ihψ.mono (le_max_right ..) b i j hi hj
      (h (ihφ.mono (le_max_left ..) b j i hj hi hφ))
  | ex φ ih => exact ih.ex
  | eg φ ih => exact ih.eg
  | eu φ ψ ihφ ihψ => exact (ihφ.mono (le_max_left ..)).eu (ihψ.mono (le_max_right ..))

/-- Below the top, `a` holds from some time on along every path. -/
theorem traces_subset_almostAlways {i : Fin (N + 1)} (hi : i < Fin.last N) :
    traces (ladder a N) (true, i) ⊆ almostAlways a := by
  refine traces_subset_iff.mpr fun π hπ => ?_
  -- the index never increases and stays below the top
  have hdesc : ∀ n, (π n).2 < Fin.last N → (π (n + 1)).2 ≤ (π n).2 := fun n hn => by
    have h : LadderStep N (π n) (π (n + 1)) := hπ.2 n
    revert h hn
    rcases π n with ⟨_ | _, k⟩ <;> rcases π (n + 1) with ⟨_ | _, l⟩ <;> intro hn h
    · exact h.elim
    · exact h
    · rcases h with h | h
      · exact h.le
      · exact absurd h.1 hn.ne
    · exact (show k = l from h).ge
  have hlt : ∀ n, (π n).2 < Fin.last N := fun n => by
    induction n with
    | zero => rw [hπ.1]; exact hi
    | succ n ih => exact (hdesc n ih).trans_lt ih
  have hanti : Antitone fun n => (π n).2 := antitone_nat_of_succ_le fun n => hdesc n (hlt n)
  -- from the time on when it is least, a visit to `t` is impossible after an `s`
  obtain ⟨n, hn⟩ : ∃ n, ∀ m, (π n).2 ≤ (π m).2 := by
    obtain ⟨n, -, hmin⟩ :=
      exists_minimalFor_of_wellFoundedLT (fun _ : ℕ => True) (fun n => (π n).2) ⟨0, trivial⟩
    exact ⟨n, fun m => (le_total _ _).elim id (hmin (j := m) trivial)⟩
  have hconst : ∀ m, n ≤ m → (π m).2 = (π n).2 := fun m hm => le_antisymm (hanti hm) (hn m)
  have hstay : ∀ m, n ≤ m → (π (m + 1)).1 = true := fun m hm => by
    have h : LadderStep N (π m) (π (m + 1)) := hπ.2 m
    have heq : (π (m + 1)).2 = (π m).2 := (hconst _ (by omega)).trans (hconst m hm).symm
    have hltm := hlt m
    revert h heq hltm
    rcases π m with ⟨_ | _, k⟩ <;> rcases π (m + 1) with ⟨_ | _, l⟩ <;> intro h heq hltm
    · exact h.elim
    · rfl
    · rcases h with h | h
      · exact absurd heq h.ne
      · exact absurd h.1 hltm.ne
    · rfl
  refine ⟨n + 1, fun m hm => ?_⟩
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' (show 1 ≤ m by omega)
  exact ⟨rfl, hstay m (by omega)⟩

/-- At the top there is a path on which `a` fails again and again. -/
theorem not_traces_subset_almostAlways :
    ¬ traces (ladder a N) (true, Fin.last N) ⊆ almostAlways a := by
  intro h
  have hπ : (fun n => (decide (n % 2 = 0), Fin.last N)) ∈
      (ladder a N).paths (true, Fin.last N) := by
    refine ⟨rfl, fun n => ?_⟩
    dsimp only
    rcases Nat.mod_two_eq_zero_or_one n with h | h
    · rw [decide_eq_true h, decide_eq_false (by omega)]
      exact .inr ⟨rfl, rfl⟩
    · rw [decide_eq_false (by omega), decide_eq_true (show (n + 1) % 2 = 0 by omega)]
      exact le_refl (Fin.last N)
  obtain ⟨n, hn⟩ := traces_subset_iff.mp h _ hπ
  have : (2 * n + 1) % 2 = 0 := of_decide_eq_true (hn (2 * n + 1) (by omega)).2
  omega

end Ladder

/-- No formula of CTL says that on every path `a` holds from some time on. This is so already when
only finite systems are considered. -/
theorem not_exists_formula_almostAlways (a : Atom) :
    ¬ ∃ φ : Formula Atom, ∀ (State : Type) [Finite State] (M : TransitionSystem State Atom)
      (s : State), Holds M s φ ↔ traces M s ⊆ almostAlways a := by
  rintro ⟨φ, h⟩
  let N := Ladder.depth φ + 1
  let i : Fin (N + 1) := ⟨Ladder.depth φ, by omega⟩
  have hi : i < Fin.last N := Fin.lt_def.mpr (Nat.lt_succ_self _)
  refine Ladder.not_traces_subset_almostAlways (N := N) ((h _ (ladder a N) _).mp ?_)
  exact Ladder.stableFrom_depth a N φ true i (Fin.last N) le_rfl (Nat.le_succ _)
    ((h _ (ladder a N) _).mpr (Ladder.traces_subset_almostAlways hi))

end ComputationTreeLogic
