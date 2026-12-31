# computation-tree-logic

[![CI](https://github.com/moenarch-research/computation-tree-logic/actions/workflows/ci.yml/badge.svg)](https://github.com/moenarch-research/computation-tree-logic/actions/workflows/ci.yml)

Computation tree logic (CTL) on serial transition systems, with a model checker that is proved correct, in Lean 4 on top of Mathlib.

**[Tour with examples](https://moenarch-research.github.io/computation-tree-logic/)** · [all definitions and theorems](https://moenarch-research.github.io/computation-tree-logic/reference/)

## Contents

| Module | What it covers |
| --- | --- |
| [`ComputationTreeLogic.System`](ComputationTreeLogic/System.lean) | serial transition systems, infinite paths, predecessors, reachability |
| [`ComputationTreeLogic.Formula`](ComputationTreeLogic/Formula.lean) | CTL formulas and their truth at a state; the derived operators and their meaning on paths; expansion laws |
| [`ComputationTreeLogic.Fixpoint`](ComputationTreeLogic/Fixpoint.lean) | `EF`, `AF`, `E U`, `A U` as least and `EG`, `AG` as greatest fixed points |
| [`ComputationTreeLogic.ModelChecker`](ComputationTreeLogic/ModelChecker.lean) | a model checker for finite systems, its correctness, and `Decidable` instances |
| [`ComputationTreeLogic.Bisimulation`](ComputationTreeLogic/Bisimulation.lean) | CTL is invariant under bisimulation; on finitely branching systems, bisimilar states are the ones that satisfy the same formulas |
| [`ComputationTreeLogic.LinearTime`](ComputationTreeLogic/LinearTime.lean) | CTL and linear time: `F G a` is not expressible in CTL, and `AG EF a` is not a linear-time property |

The systems may be infinite, except for the model checker. On a concrete finite system, `decide` settles whether a formula is true at a state.

For example:

```lean
theorem not_exists_formula_almostAlways (a : Atom) :
    ¬ ∃ φ : Formula Atom, ∀ (State : Type) [Finite State] (M : TransitionSystem State Atom)
      (s : State), Holds M s φ ↔ traces M s ⊆ almostAlways a
```

## Use

Add this to `lakefile.toml`:

```toml
[[require]]
name = "ComputationTreeLogic"
git = "https://github.com/moenarch-research/computation-tree-logic"
rev = "v0.1.0"
```

Then `import ComputationTreeLogic`, or a single module. Version 0.1.0 is built with Lean 4.37.1 and Mathlib v4.37.1. Names may still change before 1.0.

## Scope

Every state must have a successor. Missing are:

* a decision procedure for satisfiability and validity, and a proof calculus;
* CTL\* and fairness assumptions;
* statements about the running time of the model checker, which is written to be simple and is not efficient. Counterexample paths are not returned.

Linear-time properties are sets of traces here. The syntax of linear temporal logic is not part of this library.

## Related work

* [floatshadow/mepy](https://github.com/floatshadow/mepy) covers more of the theory: CTL and CTL\*, the fixed points, invariance under bisimulation, the translation to the modal μ-calculus, and the comparison of CTL with linear temporal logic in both directions. The documentation is in Chinese.
* [larskuhtz/temporal-logic](https://github.com/larskuhtz/temporal-logic) proves results about the complexity of checking CTL and CTL\* on finite trees.
* [emberian/dregg](https://github.com/emberian/dregg) defines the CTL operators as fixed points on the states of its own system, without formulas.
* [loganrjmurphy/lean-temporal](https://github.com/loganrjmurphy/lean-temporal) defines CTL in Lean 3.
* [JLaumen/mc-hammer](https://github.com/JLaumen/mc-hammer) checks safety and liveness properties of circuits and state machines with an external model checker, whose certificates Lean verifies. It is made for much larger systems than `check`.

What this library adds is a model checker for CTL formulas that runs inside Lean and is proved correct, and the converse for bisimulation on finitely branching systems.

## Checks

CI builds the library with warnings as errors, runs the Batteries linters, and replays the proofs with `leanchecker`. A test makes sure that every declaration uses at most Lean’s standard axioms `propext`, `Classical.choice` and `Quot.sound`, so there is no `sorry`.

A second workflow runs `lake check --paranoid`. It replays the library, with everything it uses from Lean and Mathlib, through Lean’s kernel and the independent checkers lean4lean, nanoda, con-leche and con-ron.

To run the checks yourself:

```sh
lake exe cache get
lake build --wfail
lake test
lake lint
lake check --paranoid # slow, needs bubblewrap
```

## References

* E. M. Clarke and E. A. Emerson, *Design and synthesis of synchronization skeletons using branching time temporal logic*, 1981
* E. A. Emerson and E. M. Clarke, *Characterizing correctness properties of parallel programs using fixpoints*, ICALP 1980
* E. M. Clarke, E. A. Emerson and A. P. Sistla, *Automatic verification of finite-state concurrent systems using temporal logic specifications*, ACM TOPLAS 8, 1986
* E. A. Emerson and J. Y. Halpern, *“Sometimes” and “not never” revisited: on branching versus linear time temporal logic*, Journal of the ACM 33, 1986
* M. Hennessy and R. Milner, *Algebraic laws for nondeterminism and concurrency*, Journal of the ACM 32, 1985
* M. C. Browne, E. M. Clarke and O. Grumberg, *Characterizing finite Kripke structures in propositional temporal logic*, Theoretical Computer Science 59, 1988
* C. Baier and J.-P. Katoen, *Principles of Model Checking*, 2008

## Origin

Written for moenarch-research.

## Licence

[Apache 2.0](LICENSE)
