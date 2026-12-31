/-
Copyright (c) 2026 Moritz Brantner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Moritz Brantner
-/
module

public import ComputationTreeLogic.Formula
public import Mathlib.Data.Set.Finite.Basic

/-!
# Bisimulation

A bisimulation between two transition systems relates states with the same label such that every
step on one side can be answered by a step on the other side. Bisimilar states satisfy the same
formulas of CTL. If every state has only finitely many successors, the converse holds as well. Its
proof uses no temporal operator but `EX`; the theorem is stated for agreement on all formulas.

## Main definitions

* `ComputationTreeLogic.IsBisimulation`, `ComputationTreeLogic.Bisimilar`.

## Main statements

* `ComputationTreeLogic.IsBisimulation.holds_iff`: CTL is invariant under bisimulation.
* `ComputationTreeLogic.IsBisimulation.exists_path`: paths can be lifted along a bisimulation.
* `ComputationTreeLogic.bisimilar_iff_forall_holds_iff`: on finitely branching systems, bisimilarity
  is agreement on all formulas (Hennessy and Milner).

## References

* M. Hennessy and R. Milner, *Algebraic laws for nondeterminism and concurrency*, Journal of the ACM
  32, 1985
* M. C. Browne, E. M. Clarke and O. Grumberg, *Characterizing finite Kripke structures in
  propositional temporal logic*, Theoretical Computer Science 59, 1988
* C. Baier and J.-P. Katoen, *Principles of Model Checking*, 2008, chapter 7
-/

@[expose] public section

namespace ComputationTreeLogic

open Formula TransitionSystem

variable {S T U Atom : Type*}
variable {M : TransitionSystem S Atom} {N : TransitionSystem T Atom} {K : TransitionSystem U Atom}

/-- `R` is a bisimulation between `M` and `N`. -/
structure IsBisimulation (M : TransitionSystem S Atom) (N : TransitionSystem T Atom)
    (R : S → T → Prop) : Prop where
  /-- Related states have the same label. -/
  label_eq : ∀ {s t}, R s t → M.label s = N.label t
  /-- Steps of `M` are answered in `N`. -/
  forth : ∀ {s t s'}, R s t → M.step s s' → ∃ t', N.step t t' ∧ R s' t'
  /-- Steps of `N` are answered in `M`. -/
  back : ∀ {s t t'}, R s t → N.step t t' → ∃ s', M.step s s' ∧ R s' t'

/-- `s` and `t` are bisimilar: some bisimulation relates them. -/
def Bisimilar (M : TransitionSystem S Atom) (N : TransitionSystem T Atom) (s : S) (t : T) : Prop :=
  ∃ R, IsBisimulation M N R ∧ R s t

/-- The converse of a bisimulation is a bisimulation. -/
theorem IsBisimulation.symm {R : S → T → Prop} (h : IsBisimulation M N R) :
    IsBisimulation N M (fun t s => R s t) :=
  ⟨fun hR => (h.label_eq hR).symm, h.back, h.forth⟩

/-- Every state is bisimilar to itself. -/
theorem Bisimilar.refl (M : TransitionSystem S Atom) (s : S) : Bisimilar M M s s :=
  ⟨Eq, ⟨fun h => h ▸ rfl, fun h h' => ⟨_, h ▸ h', rfl⟩, fun h h' => ⟨_, h ▸ h', rfl⟩⟩, rfl⟩

/-- Bisimilarity is symmetric. -/
theorem Bisimilar.symm {s : S} {t : T} (h : Bisimilar M N s t) : Bisimilar N M t s :=
  let ⟨_, hR, hst⟩ := h; ⟨_, hR.symm, hst⟩

/-- Bisimilarity is transitive. -/
theorem Bisimilar.trans {s : S} {t : T} {u : U} (h : Bisimilar M N s t) (h' : Bisimilar N K t u) :
    Bisimilar M K s u := by
  obtain ⟨R, hR, hst⟩ := h
  obtain ⟨Q, hQ, htu⟩ := h'
  refine ⟨fun s u => ∃ t, R s t ∧ Q t u, ⟨?_, ?_, ?_⟩, t, hst, htu⟩
  · rintro s u ⟨t, h, h'⟩
    exact (hR.label_eq h).trans (hQ.label_eq h')
  · rintro s u s' ⟨t, h, h'⟩ hs
    obtain ⟨t', ht, hRt⟩ := hR.forth h hs
    obtain ⟨u', hu, hQu⟩ := hQ.forth h' ht
    exact ⟨u', hu, t', hRt, hQu⟩
  · rintro s u u' ⟨t, h, h'⟩ hu
    obtain ⟨t', ht, hQt⟩ := hQ.back h' hu
    obtain ⟨s', hs, hRs⟩ := hR.back h ht
    exact ⟨s', hs, t', hRs, hQt⟩

/-- A path on one side is matched, state by state, by a path on the other side. -/
theorem IsBisimulation.exists_path {R : S → T → Prop} (hR : IsBisimulation M N R) {s : S} {t : T}
    (hst : R s t) {π : ℕ → S} (hπ : π ∈ M.paths s) :
    ∃ ρ ∈ N.paths t, ∀ n, R (π n) (ρ n) := by
  classical
  have hnext : ∀ n y, ∃ y', R (π n) y → N.step y y' ∧ R (π (n + 1)) y' := fun n y => by
    by_cases h : R (π n) y
    · exact (hR.forth h (hπ.2 n)).imp fun _ h _ => h
    · exact ⟨y, fun h' => absurd h' h⟩
  choose next hnext using hnext
  let ρ : ℕ → T := fun n => Nat.rec t next n
  have hρ : ∀ n, R (π n) (ρ n) := fun n => by
    induction n with
    | zero => exact hπ.1.symm ▸ hst
    | succ n ih => exact (hnext n _ ih).2
  exact ⟨ρ, ⟨rfl, fun n => (hnext n _ (hρ n)).1⟩, hρ⟩

/-- Related states satisfy the same formulas. -/
theorem IsBisimulation.holds_iff {R : S → T → Prop} (hR : IsBisimulation M N R) {s : S} {t : T}
    (hst : R s t) (φ : Formula Atom) : Holds M s φ ↔ Holds N t φ := by
  induction φ generalizing s t with
  | atom a => rw [holds_atom, holds_atom, hR.label_eq hst]
  | falsum => rfl
  | imp φ ψ ihφ ihψ => exact imp_congr (ihφ hst) (ihψ hst)
  | ex φ ih =>
    constructor
    · rintro ⟨s', hs, h⟩
      obtain ⟨t', ht, hR'⟩ := hR.forth hst hs
      exact ⟨t', ht, (ih hR').mp h⟩
    · rintro ⟨t', ht, h⟩
      obtain ⟨s', hs, hR'⟩ := hR.back hst ht
      exact ⟨s', hs, (ih hR').mpr h⟩
  | eg φ ih =>
    constructor
    · rintro ⟨π, hπ, h⟩
      obtain ⟨ρ, hρ, hR'⟩ := hR.exists_path hst hπ
      exact ⟨ρ, hρ, fun n => (ih (hR' n)).mp (h n)⟩
    · rintro ⟨ρ, hρ, h⟩
      obtain ⟨π, hπ, hR'⟩ := hR.symm.exists_path hst hρ
      exact ⟨π, hπ, fun n => (ih (hR' n)).mpr (h n)⟩
  | eu φ ψ ihφ ihψ =>
    constructor
    · rintro ⟨π, hπ, k, hk, h⟩
      obtain ⟨ρ, hρ, hR'⟩ := hR.exists_path hst hπ
      exact ⟨ρ, hρ, k, (ihψ (hR' k)).mp hk, fun j hj => (ihφ (hR' j)).mp (h j hj)⟩
    · rintro ⟨ρ, hρ, k, hk, h⟩
      obtain ⟨π, hπ, hR'⟩ := hR.symm.exists_path hst hρ
      exact ⟨π, hπ, k, (ihψ (hR' k)).mpr hk, fun j hj => (ihφ (hR' j)).mpr (h j hj)⟩

/-- Bisimilar states satisfy the same formulas. -/
theorem Bisimilar.holds_iff {s : S} {t : T} (h : Bisimilar M N s t) (φ : Formula Atom) :
    Holds M s φ ↔ Holds N t φ :=
  let ⟨_, hR, hst⟩ := h; hR.holds_iff hst φ

/-- A state that differs from each of finitely many states by some formula differs from all of them
by a single formula. -/
theorem exists_separating_formula {s : S} {A : Set T} (hA : A.Finite)
    (h : ∀ t ∈ A, ∃ φ : Formula Atom, ¬ (Holds M s φ ↔ Holds N t φ)) :
    ∃ φ : Formula Atom, Holds M s φ ∧ ∀ t ∈ A, ¬ Holds N t φ := by
  induction A, hA using Set.Finite.induction_on with
  | empty => exact ⟨verum, holds_verum, by simp⟩
  | @insert t A _ _ ih =>
    obtain ⟨φ, hφ, hA⟩ := ih fun u hu => h u (.inr hu)
    obtain ⟨ψ, hψ⟩ := h t (.inl rfl)
    by_cases hs : Holds M s ψ
    · refine ⟨φ.conj ψ, holds_conj.mpr ⟨hφ, hs⟩, ?_⟩
      rintro u (rfl | hu) hcon
      · exact hψ (iff_of_true hs (holds_conj.mp hcon).2)
      · exact hA u hu (holds_conj.mp hcon).1
    · refine ⟨φ.conj ψ.neg, holds_conj.mpr ⟨hφ, hs⟩, ?_⟩
      rintro u (rfl | hu) hcon
      · exact hψ (iff_of_false hs (holds_conj.mp hcon).2)
      · exact hA u hu (holds_conj.mp hcon).1

/-- Agreement on all formulas is a bisimulation between finitely branching systems. -/
theorem isBisimulation_forall_holds_iff (hM : ∀ s, {s' | M.step s s'}.Finite)
    (hN : ∀ t, {t' | N.step t t'}.Finite) :
    IsBisimulation M N (fun s t => ∀ φ, Holds M s φ ↔ Holds N t φ) where
  label_eq h := Set.ext fun a => h (.atom a)
  forth := by
    intro s t s' h hs
    by_contra hcon
    obtain ⟨φ, hφ, hno⟩ := exists_separating_formula (M := M) (N := N) (s := s') (hN t)
      fun t' ht => by
        by_contra hall
        exact hcon ⟨t', ht, fun φ => not_not.mp fun hne => hall ⟨φ, hne⟩⟩
    obtain ⟨t', ht, hφ'⟩ := (h (.ex φ)).mp ⟨s', hs, hφ⟩
    exact hno t' ht hφ'
  back := by
    intro s t t' h ht
    by_contra hcon
    obtain ⟨φ, hφ, hno⟩ := exists_separating_formula (M := N) (N := M) (s := t') (hM s)
      fun s' hs => by
        by_contra hall
        exact hcon ⟨s', hs, fun φ => not_not.mp fun hne => hall ⟨φ, fun h => hne h.symm⟩⟩
    obtain ⟨s', hs, hφ'⟩ := (h (.ex φ)).mpr ⟨t', ht, hφ⟩
    exact hno s' hs hφ'

/-- On finitely branching systems, two states are bisimilar if and only if they satisfy the same
formulas. -/
theorem bisimilar_iff_forall_holds_iff (hM : ∀ s, {s' | M.step s s'}.Finite)
    (hN : ∀ t, {t' | N.step t t'}.Finite) {s : S} {t : T} :
    Bisimilar M N s t ↔ ∀ φ, Holds M s φ ↔ Holds N t φ :=
  ⟨Bisimilar.holds_iff, fun h => ⟨_, isBisimulation_forall_holds_iff hM hN, h⟩⟩

end ComputationTreeLogic
