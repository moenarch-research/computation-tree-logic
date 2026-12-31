/-
Copyright (c) 2026 Moritz Brantner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Moritz Brantner
-/
module

public import ComputationTreeLogic.System
public import Mathlib.Data.Nat.Find
public import Mathlib.Tactic.Push
public import Mathlib.Tactic.Tauto

/-!
# Computation tree logic: formulas and truth

The state formulas of computation tree logic (CTL). The primitive temporal operators are `EX`, `EG`
and `E(· U ·)`. The other operators `AX`, `EF`, `AF`, `AG` and `A(· U ·)` are defined from them, and
the lemmas `holds_ax`, `holds_ef`, `holds_af`, `holds_ag` and `holds_au` show that they have their
usual meaning in terms of paths.

## Main definitions

* `ComputationTreeLogic.Formula`: the formulas over a type of atoms.
* `ComputationTreeLogic.Holds`: truth of a formula at a state.
* `ComputationTreeLogic.Entails`, `ComputationTreeLogic.Equivalent`: over all transition systems.

## Main statements

* `ComputationTreeLogic.holds_au`: `A(φ U ψ)`, defined as `¬E(¬ψ U (¬φ ∧ ¬ψ)) ∧ ¬EG ¬ψ`, says that
  `φ U ψ` holds on every path.
* `ComputationTreeLogic.holds_ef_iff_reachable`, `ComputationTreeLogic.holds_ag_iff_reachable`:
  `EF` and `AG` speak about the reachable states.

## References

* E. M. Clarke and E. A. Emerson, *Design and synthesis of synchronization skeletons using branching
  time temporal logic*, 1981
* C. Baier and J.-P. Katoen, *Principles of Model Checking*, 2008, sections 6.1 and 6.2
-/

@[expose] public section

universe u v

namespace ComputationTreeLogic

/-- State formulas of computation tree logic over the atoms `Atom`. -/
inductive Formula (Atom : Type*) where
  /-- An atomic formula. -/
  | atom : Atom → Formula Atom
  /-- Falsity. -/
  | falsum : Formula Atom
  /-- Implication. -/
  | imp : Formula Atom → Formula Atom → Formula Atom
  /-- `EX φ`: some successor satisfies `φ`. -/
  | ex : Formula Atom → Formula Atom
  /-- `EG φ`: on some path `φ` holds at every state. -/
  | eg : Formula Atom → Formula Atom
  /-- `E(φ U ψ)`: on some path `ψ` holds at some state, and `φ` holds until then. -/
  | eu : Formula Atom → Formula Atom → Formula Atom
  deriving Repr, DecidableEq

namespace Formula

variable {Atom : Type*}

/-- Negation: `φ → ⊥`. -/
def neg (φ : Formula Atom) : Formula Atom := .imp φ .falsum

/-- Truth: `⊥ → ⊥`. -/
def verum : Formula Atom := .imp .falsum .falsum

/-- Conjunction: `¬(φ → ¬ψ)`. -/
def conj (φ ψ : Formula Atom) : Formula Atom := neg (.imp φ (neg ψ))

/-- Disjunction: `¬φ → ψ`. -/
def disj (φ ψ : Formula Atom) : Formula Atom := .imp (neg φ) ψ

/-- `AX φ`, "all successors satisfy `φ`": `¬EX ¬φ`. -/
def ax (φ : Formula Atom) : Formula Atom := neg (.ex (neg φ))

/-- `EF φ`, "`φ` is reachable": `E(⊤ U φ)`. -/
def ef (φ : Formula Atom) : Formula Atom := .eu verum φ

/-- `AF φ`, "`φ` is inevitable": `¬EG ¬φ`. -/
def af (φ : Formula Atom) : Formula Atom := neg (.eg (neg φ))

/-- `AG φ`, "`φ` is invariant": `¬EF ¬φ`. -/
def ag (φ : Formula Atom) : Formula Atom := neg (ef (neg φ))

/-- `A(φ U ψ)`: `¬E(¬ψ U (¬φ ∧ ¬ψ)) ∧ ¬EG ¬ψ`. -/
def au (φ ψ : Formula Atom) : Formula Atom :=
  conj (neg (.eu (neg ψ) (conj (neg φ) (neg ψ)))) (neg (.eg (neg ψ)))

end Formula

open Formula TransitionSystem

variable {State Atom : Type*}

/-- `Holds M s φ`: the formula `φ` is true at the state `s` of `M`. -/
def Holds (M : TransitionSystem State Atom) (s : State) : Formula Atom → Prop
  | .atom a => a ∈ M.label s
  | .falsum => False
  | .imp φ ψ => Holds M s φ → Holds M s ψ
  | .ex φ => ∃ t, M.step s t ∧ Holds M t φ
  | .eg φ => ∃ π ∈ M.paths s, ∀ n, Holds M (π n) φ
  | .eu φ ψ => ∃ π ∈ M.paths s, ∃ k, Holds M (π k) ψ ∧ ∀ j < k, Holds M (π j) φ

section Holds

variable {M : TransitionSystem State Atom} {s : State} {φ ψ : Formula Atom}

@[simp] theorem holds_atom {a : Atom} : Holds M s (.atom a) ↔ a ∈ M.label s := Iff.rfl

@[simp] theorem holds_falsum : Holds M s .falsum ↔ False := Iff.rfl

@[simp] theorem holds_imp : Holds M s (.imp φ ψ) ↔ (Holds M s φ → Holds M s ψ) := Iff.rfl

/-- The truth condition of `EX φ`: some successor satisfies `φ`. -/
theorem holds_ex : Holds M s (.ex φ) ↔ ∃ t, M.step s t ∧ Holds M t φ := Iff.rfl

/-- The truth condition of `EG φ`: on some path `φ` holds at every state. -/
theorem holds_eg : Holds M s (.eg φ) ↔ ∃ π ∈ M.paths s, ∀ n, Holds M (π n) φ := Iff.rfl

/-- The truth condition of `E(φ U ψ)`: on some path `ψ` holds at some state, and `φ` holds until
then. -/
theorem holds_eu : Holds M s (.eu φ ψ) ↔
    ∃ π ∈ M.paths s, ∃ k, Holds M (π k) ψ ∧ ∀ j < k, Holds M (π j) φ := Iff.rfl

@[simp] theorem holds_neg : Holds M s φ.neg ↔ ¬ Holds M s φ := Iff.rfl

@[simp] theorem holds_verum : Holds M s verum := id

@[simp] theorem holds_conj : Holds M s (φ.conj ψ) ↔ Holds M s φ ∧ Holds M s ψ := by
  simp [conj]

@[simp] theorem holds_disj : Holds M s (φ.disj ψ) ↔ Holds M s φ ∨ Holds M s ψ := by
  simp [disj, or_iff_not_imp_left]

/-- `EX φ` in terms of paths: `φ` holds at the second state of some path. -/
theorem holds_ex_iff_exists_path : Holds M s (.ex φ) ↔ ∃ π ∈ M.paths s, Holds M (π 1) φ := by
  constructor
  · rintro ⟨t, hst, ht⟩
    obtain ⟨π, hπ, rfl⟩ := step_iff_exists_path.mp hst
    exact ⟨π, hπ, ht⟩
  · rintro ⟨π, hπ, h⟩
    exact ⟨π 1, step_iff_exists_path.mpr ⟨π, hπ, rfl⟩, h⟩

/-- `AX φ`: all successors satisfy `φ`. -/
theorem holds_ax : Holds M s φ.ax ↔ ∀ t, M.step s t → Holds M t φ := by
  simp [ax, holds_ex]

/-- `EF φ`: on some path `φ` holds at some state. -/
theorem holds_ef : Holds M s φ.ef ↔ ∃ π ∈ M.paths s, ∃ n, Holds M (π n) φ := by
  simp [ef, holds_eu]

/-- `AF φ`: on every path `φ` holds at some state. -/
theorem holds_af : Holds M s φ.af ↔ ∀ π ∈ M.paths s, ∃ n, Holds M (π n) φ := by
  simp [af, holds_eg]

/-- `AG φ`: on every path `φ` holds at every state. -/
theorem holds_ag : Holds M s φ.ag ↔ ∀ π ∈ M.paths s, ∀ n, Holds M (π n) φ := by
  simp [ag, holds_ef]

/-- `A(φ U ψ)`: on every path `ψ` holds at some state, and `φ` holds until then. -/
theorem holds_au : Holds M s (φ.au ψ) ↔
    ∀ π ∈ M.paths s, ∃ k, Holds M (π k) ψ ∧ ∀ j < k, Holds M (π j) φ := by
  classical
  rw [au, holds_conj, holds_neg, holds_neg, holds_eu, holds_eg]
  constructor
  · rintro ⟨hU, hG⟩ π hπ
    have hex : ∃ k, Holds M (π k) ψ := by
      by_contra h
      exact hG ⟨π, hπ, fun n hn => h ⟨n, hn⟩⟩
    refine ⟨Nat.find hex, Nat.find_spec hex, fun j hj => ?_⟩
    by_contra hφ
    exact hU ⟨π, hπ, j, holds_conj.mpr ⟨hφ, Nat.find_min hex hj⟩,
      fun i hi => Nat.find_min hex (hi.trans hj)⟩
  · refine fun h => ⟨?_, ?_⟩
    · rintro ⟨π, hπ, k, hk, hbefore⟩
      obtain ⟨hφ, hψ⟩ := holds_conj.mp hk
      obtain ⟨l, hl, hl'⟩ := h π hπ
      rcases lt_trichotomy l k with hlt | rfl | hlt
      · exact hbefore l hlt hl
      · exact hψ hl
      · exact hφ (hl' k hlt)
    · rintro ⟨π, hπ, hall⟩
      obtain ⟨l, hl, -⟩ := h π hπ
      exact hall l hl

/-- `EF φ`: some reachable state satisfies `φ`. -/
theorem holds_ef_iff_reachable :
    Holds M s φ.ef ↔ ∃ t, Relation.ReflTransGen M.step s t ∧ Holds M t φ := by
  simp only [holds_ef, reflTransGen_iff_exists_path]
  constructor
  · rintro ⟨π, hπ, n, h⟩
    exact ⟨_, ⟨π, hπ, n, rfl⟩, h⟩
  · rintro ⟨_, ⟨π, hπ, n, rfl⟩, h⟩
    exact ⟨π, hπ, n, h⟩

/-- `AG φ`: every reachable state satisfies `φ`. -/
theorem holds_ag_iff_reachable :
    Holds M s φ.ag ↔ ∀ t, Relation.ReflTransGen M.step s t → Holds M t φ := by
  rw [ag, holds_neg, holds_ef_iff_reachable]
  simp

/-- `AF φ` is `A(⊤ U φ)`. -/
theorem holds_au_verum : Holds M s (verum.au φ) ↔ Holds M s φ.af := by
  simp [holds_au, holds_af]

end Holds

/-! ### Expansion laws -/

section Expansion

variable {M : TransitionSystem State Atom} {s : State} (φ ψ : Formula Atom)

/-- The expansion law of `EG φ`: `φ` holds now, and `EG φ` at some successor. -/
theorem holds_eg_iff_expansion :
    Holds M s (.eg φ) ↔ Holds M s φ ∧ ∃ t, M.step s t ∧ Holds M t (.eg φ) := by
  constructor
  · rintro ⟨π, hπ, h⟩
    refine ⟨hπ.1 ▸ h 0, π 1, step_iff_exists_path.mpr ⟨π, hπ, rfl⟩, _, suffix_mem_paths hπ 1,
      fun n => h (1 + n)⟩
  · rintro ⟨hs, t, hst, π, hπ, h⟩
    exact ⟨_, cons_mem_paths hst hπ, fun | 0 => hs | n + 1 => h n⟩

/-- The expansion law of `E(φ U ψ)`: `ψ` holds now, or `φ` holds now and `E(φ U ψ)` at some
successor. -/
theorem holds_eu_iff_expansion : Holds M s (.eu φ ψ) ↔
    Holds M s ψ ∨ Holds M s φ ∧ ∃ t, M.step s t ∧ Holds M t (.eu φ ψ) := by
  constructor
  · rintro ⟨π, hπ, k, hk, h⟩
    rcases k with _ | k
    · exact .inl (hπ.1 ▸ hk)
    · refine .inr ⟨hπ.1 ▸ h 0 k.succ_pos, π 1, step_iff_exists_path.mpr ⟨π, hπ, rfl⟩, _,
        suffix_mem_paths hπ 1, k, Nat.add_comm 1 k ▸ hk, fun j hj => h (1 + j) (by omega)⟩
  · rintro (hs | ⟨hs, t, hst, π, hπ, k, hk, h⟩)
    · obtain ⟨π, hπ⟩ := M.paths_nonempty s
      exact ⟨π, hπ, 0, hπ.1.symm ▸ hs, fun j hj => absurd hj j.not_lt_zero⟩
    · exact ⟨_, cons_mem_paths hst hπ, k + 1, hk,
        fun | 0, _ => hs | j + 1, hj => h j (by omega)⟩

/-- The expansion law of `A(φ U ψ)`: `ψ` holds now, or `φ` holds now and `A(φ U ψ)` at all
successors. -/
theorem holds_au_iff_expansion : Holds M s (φ.au ψ) ↔
    Holds M s ψ ∨ Holds M s φ ∧ ∀ t, M.step s t → Holds M t (φ.au ψ) := by
  simp only [holds_au]
  constructor
  · intro h
    by_cases hψ : Holds M s ψ
    · exact .inl hψ
    refine .inr ⟨?_, fun t hst π hπ => ?_⟩
    · obtain ⟨π, hπ⟩ := M.paths_nonempty s
      obtain ⟨k, hk, h⟩ := h π hπ
      rcases k with _ | k
      · exact absurd (hπ.1 ▸ hk) hψ
      · exact hπ.1 ▸ h 0 k.succ_pos
    · obtain ⟨k, hk, h⟩ := h _ (cons_mem_paths hst hπ)
      rcases k with _ | k
      · exact absurd hk hψ
      · exact ⟨k, hk, fun j hj => h (j + 1) (by omega)⟩
  · rintro (hs | ⟨hs, h⟩) π hπ
    · exact ⟨0, hπ.1.symm ▸ hs, fun j hj => absurd hj j.not_lt_zero⟩
    · obtain ⟨k, hk, hj⟩ :=
        h (π 1) (step_iff_exists_path.mpr ⟨π, hπ, rfl⟩) _ (suffix_mem_paths hπ 1)
      refine ⟨k + 1, Nat.add_comm 1 k ▸ hk, fun
        | 0, _ => hπ.1.symm ▸ hs
        | j + 1, hj' => Nat.add_comm 1 j ▸ hj j (by omega)⟩

/-- The expansion law of `AG φ`: `φ` holds now, and `AG φ` at all successors. -/
theorem holds_ag_iff_expansion : Holds M s φ.ag ↔
    Holds M s φ ∧ ∀ t, M.step s t → Holds M t φ.ag := by
  have := holds_eu_iff_expansion (M := M) (s := s) verum φ.neg
  simp only [ag, ef, holds_neg, holds_verum, true_and] at this ⊢
  rw [this]
  push Not
  rfl

variable {φ ψ}

/-- What contains `ψ` and is reached from `φ` backwards contains `E(φ U ψ)`. -/
theorem Holds.eu_induction {S : Set State} (h : Holds M s (.eu φ ψ))
    (hψ : ∀ x, Holds M x ψ → x ∈ S)
    (hφ : ∀ x y, Holds M x φ → M.step x y → Holds M y (.eu φ ψ) → y ∈ S → x ∈ S) : s ∈ S := by
  obtain ⟨π, hπ, k, hk, h⟩ := h
  induction k generalizing s π with
  | zero => exact hψ s (hπ.1 ▸ hk)
  | succ k ih =>
    have hπ' := suffix_mem_paths hπ 1
    have hk' : Holds M (π (1 + k)) ψ := Nat.add_comm 1 k ▸ hk
    have h' : ∀ j < k, Holds M (π (1 + j)) φ := fun j hj => h (1 + j) (by omega)
    exact hφ s (π 1) (hπ.1 ▸ h 0 k.succ_pos) (step_iff_exists_path.mpr ⟨π, hπ, rfl⟩)
      ⟨_, hπ', k, hk', h'⟩ (ih _ hπ' hk' h')

end Expansion

/-! ### Entailment -/

/-- `φ` entails `ψ`: at every state of every transition system with states in `Type u`, `ψ` is true
if `φ` is. -/
def Entails {Atom : Type v} (φ ψ : Formula Atom) : Prop :=
  ∀ (State : Type u) (M : TransitionSystem State Atom) (s : State), Holds M s φ → Holds M s ψ

/-- `φ` and `ψ` are equivalent: they are true at the same states of every transition system with
states in `Type u`. -/
def Equivalent {Atom : Type v} (φ ψ : Formula Atom) : Prop :=
  ∀ (State : Type u) (M : TransitionSystem State Atom) (s : State), Holds M s φ ↔ Holds M s ψ

section Laws

variable {Atom : Type v} (φ ψ : Formula Atom)

/-- `AF AG φ` entails `AG EF φ`: what becomes invariant on every path stays reachable. -/
theorem af_ag_entails_ag_ef : Entails.{u} φ.ag.af φ.ef.ag := by
  intro State M s h
  rw [holds_ag_iff_reachable]
  intro t hst
  obtain ⟨π, hπ, n, rfl⟩ := reflTransGen_iff_exists_path.mp hst
  obtain ⟨m, hm⟩ := holds_af.mp h π hπ
  rw [holds_ef_iff_reachable]
  refine ⟨π (n + m), reflTransGen_of_mem_paths (suffix_mem_paths hπ n) m, ?_⟩
  rw [Nat.add_comm]
  exact holds_ag_iff_reachable.mp hm _ (reflTransGen_of_mem_paths (suffix_mem_paths hπ m) n)

/-- `EF` distributes over disjunction. -/
theorem ef_disj : Equivalent.{u} (φ.disj ψ).ef (φ.ef.disj ψ.ef) := by
  intro State M s
  simp only [holds_ef_iff_reachable, holds_disj, and_or_left, exists_or]

/-- `AG` distributes over conjunction. -/
theorem ag_conj : Equivalent.{u} (φ.conj ψ).ag (φ.ag.conj ψ.ag) := by
  intro State M s
  simp only [holds_ag, holds_conj, forall_and]

/-- `EF EF φ` is equivalent to `EF φ`. -/
theorem ef_ef : Equivalent.{u} φ.ef.ef φ.ef := by
  intro State M s
  simp only [holds_ef_iff_reachable]
  exact ⟨fun ⟨_, h, u, h', hu⟩ => ⟨u, h.trans h', hu⟩, fun ⟨t, h, ht⟩ => ⟨t, h, t, .refl, ht⟩⟩

/-- `AG AG φ` is equivalent to `AG φ`. -/
theorem ag_ag : Equivalent.{u} φ.ag.ag φ.ag := by
  intro State M s
  simp only [holds_ag_iff_reachable]
  exact ⟨fun h t ht => h t ht t .refl, fun h t ht u hu => h u (ht.trans hu)⟩

/-- `AF AF φ` is equivalent to `AF φ`. -/
theorem af_af : Equivalent.{u} φ.af.af φ.af := by
  intro State M s
  simp only [holds_af]
  constructor
  · intro h π hπ
    obtain ⟨n, hn⟩ := h π hπ
    obtain ⟨m, hm⟩ := hn _ (suffix_mem_paths hπ n)
    exact ⟨n + m, hm⟩
  · intro h π hπ
    exact ⟨0, fun ρ hρ => h ρ (hπ.1 ▸ hρ)⟩

/-- `AG φ` entails `EG φ`, since every state begins a path. -/
theorem ag_entails_eg : Entails.{u} φ.ag (.eg φ) := fun _ M s h =>
  let ⟨π, hπ⟩ := M.paths_nonempty s
  ⟨π, hπ, holds_ag.mp h π hπ⟩

/-- `AF φ` entails `EF φ`, since every state begins a path. -/
theorem af_entails_ef : Entails.{u} φ.af φ.ef := fun _ M s h =>
  let ⟨π, hπ⟩ := M.paths_nonempty s
  holds_ef.mpr ⟨π, hπ, holds_af.mp h π hπ⟩

end Laws

end ComputationTreeLogic
