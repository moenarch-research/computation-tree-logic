/-
Copyright (c) 2026 Moritz Brantner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Moritz Brantner
-/
module

public import ComputationTreeLogic.Formula
public import Mathlib.Data.Set.Lattice.Indexed
public import Mathlib.Order.FixedPoints

/-!
# Fixed point characterisations

The set of states at which a temporal formula is true is the least or the greatest fixed point of
its expansion law. The operators that promise something (`EF`, `AF`, `E U`, `A U`) are least fixed
points, the operators that maintain something (`EG`, `AG`) are greatest ones. The fixed points are
Mathlib's `OrderHom.lfp` and `OrderHom.gfp` on sets of states. The systems need not be finite.

## Main definitions

* `ComputationTreeLogic.sat`: the states at which a formula is true.
* `ComputationTreeLogic.stepEU` and its neighbours: one step of each expansion law.

## Main statements

* `ComputationTreeLogic.sat_eu`, `ComputationTreeLogic.sat_au`, `ComputationTreeLogic.sat_ef`,
  `ComputationTreeLogic.sat_af`: least fixed points.
* `ComputationTreeLogic.sat_eg`, `ComputationTreeLogic.sat_ag`: greatest fixed points.

## References

* E. A. Emerson and E. M. Clarke, *Characterizing correctness properties of parallel programs using
  fixpoints*, ICALP 1980
* C. Baier and J.-P. Katoen, *Principles of Model Checking*, 2008, section 6.4
-/

@[expose] public section

namespace ComputationTreeLogic

open Formula TransitionSystem

variable {State Atom : Type*} (M : TransitionSystem State Atom)

/-- The states at which `φ` is true. -/
def sat (φ : Formula Atom) : Set State := {s | Holds M s φ}

@[simp] theorem mem_sat {φ : Formula Atom} {s : State} : s ∈ sat M φ ↔ Holds M s φ := Iff.rfl

/-- `X ↦ B ∪ (A ∩ {some successor in X})`, the expansion law of `E(· U ·)`. -/
def stepEU (A B : Set State) : Set State →o Set State where
  toFun X := B ∪ (A ∩ M.preSome X)
  monotone' _ _ h := Set.union_subset_union_right _ (Set.inter_subset_inter_right _
    (preSome_mono h))

/-- `X ↦ B ∪ (A ∩ {all successors in X})`, the expansion law of `A(· U ·)`. -/
def stepAU (A B : Set State) : Set State →o Set State where
  toFun X := B ∪ (A ∩ M.preAll X)
  monotone' _ _ h := Set.union_subset_union_right _ (Set.inter_subset_inter_right _
    (preAll_mono h))

/-- `X ↦ B ∪ {some successor in X}`, the expansion law of `EF`. -/
def stepEF (B : Set State) : Set State →o Set State where
  toFun X := B ∪ M.preSome X
  monotone' _ _ h := Set.union_subset_union_right _ (preSome_mono h)

/-- `X ↦ B ∪ {all successors in X}`, the expansion law of `AF`. -/
def stepAF (B : Set State) : Set State →o Set State where
  toFun X := B ∪ M.preAll X
  monotone' _ _ h := Set.union_subset_union_right _ (preAll_mono h)

/-- `X ↦ A ∩ {some successor in X}`, the expansion law of `EG`. -/
def stepEG (A : Set State) : Set State →o Set State where
  toFun X := A ∩ M.preSome X
  monotone' _ _ h := Set.inter_subset_inter_right _ (preSome_mono h)

/-- `X ↦ A ∩ {all successors in X}`, the expansion law of `AG`. -/
def stepAG (A : Set State) : Set State →o Set State where
  toFun X := A ∩ M.preAll X
  monotone' _ _ h := Set.inter_subset_inter_right _ (preAll_mono h)

section apply

variable {M} {A B X : Set State} {s : State}

@[simp] theorem mem_stepEU :
    s ∈ stepEU M A B X ↔ s ∈ B ∨ s ∈ A ∧ ∃ t, M.step s t ∧ t ∈ X := Iff.rfl

@[simp] theorem mem_stepAU :
    s ∈ stepAU M A B X ↔ s ∈ B ∨ s ∈ A ∧ ∀ t, M.step s t → t ∈ X := Iff.rfl

@[simp] theorem mem_stepEF : s ∈ stepEF M B X ↔ s ∈ B ∨ ∃ t, M.step s t ∧ t ∈ X := Iff.rfl

@[simp] theorem mem_stepAF : s ∈ stepAF M B X ↔ s ∈ B ∨ ∀ t, M.step s t → t ∈ X := Iff.rfl

@[simp] theorem mem_stepEG : s ∈ stepEG M A X ↔ s ∈ A ∧ ∃ t, M.step s t ∧ t ∈ X := Iff.rfl

@[simp] theorem mem_stepAG : s ∈ stepAG M A X ↔ s ∈ A ∧ ∀ t, M.step s t → t ∈ X := Iff.rfl

end apply

variable (φ ψ : Formula Atom)

/-- `E(φ U ψ)` is the least fixed point of `X ↦ ψ ∨ (φ ∧ EX X)`. -/
theorem sat_eu : sat M (.eu φ ψ) = (stepEU M (sat M φ) (sat M ψ)).lfp := by
  refine Set.Subset.antisymm (fun s hs => ?_) (OrderHom.lfp_le _ fun s hs => ?_)
  · refine Holds.eu_induction hs (fun x hx => ?_) (fun x y hx hxy _ hy => ?_) <;>
      rw [← OrderHom.map_lfp]
    exacts [.inl hx, .inr ⟨hx, y, hxy, hy⟩]
  · exact (holds_eu_iff_expansion φ ψ).mpr hs

/-- `A(φ U ψ)` is the least fixed point of `X ↦ ψ ∨ (φ ∧ AX X)`. -/
theorem sat_au : sat M (φ.au ψ) = (stepAU M (sat M φ) (sat M ψ)).lfp := by
  classical
  set L := (stepAU M (sat M φ) (sat M ψ)).lfp with hL
  refine Set.Subset.antisymm (fun s hs => ?_) (OrderHom.lfp_le _ fun s hs => ?_)
  · -- outside the fixed point one can always step to a state outside, as long as `φ` holds
    by_contra hsL
    have hout : ∀ x ∉ L, ¬ Holds M x ψ ∧ (Holds M x φ → ∃ y, M.step x y ∧ y ∉ L) := by
      intro x hx
      rw [hL, ← OrderHom.map_lfp, ← hL, mem_stepAU] at hx
      push Not at hx
      exact hx
    have hnext : ∀ x, ∃ y, M.step x y ∧ (x ∉ L → Holds M x φ → y ∉ L) := by
      intro x
      by_cases hx : x ∉ L ∧ Holds M x φ
      · obtain ⟨y, hxy, hy⟩ := (hout x hx.1).2 hx.2
        exact ⟨y, hxy, fun _ _ => hy⟩
      · obtain ⟨y, hxy⟩ := M.serial x
        exact ⟨y, hxy, fun h h' => absurd ⟨h, h'⟩ hx⟩
    choose next hstep hstay using hnext
    have hπ : (fun n => next^[n] s) ∈ M.paths s :=
      ⟨rfl, fun n => by dsimp only; rw [Function.iterate_succ_apply']; exact hstep _⟩
    obtain ⟨k, hk, hbefore⟩ := holds_au.mp hs _ hπ
    have key : ∀ j ≤ k, next^[j] s ∉ L := by
      intro j hj
      induction j with
      | zero => exact hsL
      | succ j ih =>
        rw [Function.iterate_succ_apply']
        exact hstay _ (ih (by omega)) (hbefore j (by omega))
    exact (hout _ (key k le_rfl)).1 hk
  · exact (holds_au_iff_expansion φ ψ).mpr hs

/-- `EF φ` is the least fixed point of `X ↦ φ ∨ EX X`. -/
theorem sat_ef : sat M φ.ef = (stepEF M (sat M φ)).lfp := by
  rw [ef, sat_eu]
  exact congrArg _ (OrderHom.ext _ _ (funext fun X => Set.ext fun s => by simp))

/-- `AF φ` is the least fixed point of `X ↦ φ ∨ AX X`. -/
theorem sat_af : sat M φ.af = (stepAF M (sat M φ)).lfp := by
  rw [show sat M φ.af = sat M (verum.au φ) from Set.ext fun _ => holds_au_verum.symm, sat_au]
  exact congrArg _ (OrderHom.ext _ _ (funext fun X => Set.ext fun s => by simp))

/-- `EG φ` is the greatest fixed point of `X ↦ φ ∧ EX X`. -/
theorem sat_eg : sat M (.eg φ) = (stepEG M (sat M φ)).gfp := by
  refine Set.Subset.antisymm (OrderHom.le_gfp _ fun s hs => ?_) (fun s hs => ?_)
  · exact (holds_eg_iff_expansion φ).mp hs
  · have h : ∀ x ∈ (stepEG M (sat M φ)).gfp, x ∈ stepEG M (sat M φ) (stepEG M (sat M φ)).gfp :=
      fun x hx => by rwa [OrderHom.map_gfp]
    obtain ⟨π, hπ, hmem⟩ := exists_path_of_invariant hs fun x hx => (h x hx).2
    exact ⟨π, hπ, fun n => (h _ (hmem n)).1⟩

/-- `AG φ` is the greatest fixed point of `X ↦ φ ∧ AX X`. -/
theorem sat_ag : sat M φ.ag = (stepAG M (sat M φ)).gfp := by
  refine Set.Subset.antisymm (OrderHom.le_gfp _ fun s hs => ?_) (fun s hs => ?_)
  · exact (holds_ag_iff_expansion φ).mp hs
  · have h : ∀ x ∈ (stepAG M (sat M φ)).gfp, x ∈ stepAG M (sat M φ) (stepAG M (sat M φ)).gfp :=
      fun x hx => by rwa [OrderHom.map_gfp]
    refine holds_ag_iff_reachable.mpr fun t hst => (h t ?_).1
    induction hst with
    | refl => exact hs
    | tail _ hbc ih => exact (h _ ih).2 _ hbc

end ComputationTreeLogic
