# Optimal pebbling of both width-seven staircases

This Lean 4 project determines the minimum for every length. It uses the conventions in [Győri, Katona, Papp and Tompkins, The optimal pebbling number of staircase graphs](https://arxiv.org/pdf/1611.09686#page=3). In the integer square lattice take 1 ≤ i+j ≤ 7 and p ≤ i−j < p+n. The unprimed graph has p=0 and starts with three vertices. The primed graph has p=1 and starts with four.

A move replaces two pebbles on a vertex by one on a neighbour. Each target must be reachable separately from the original placement.

## The answer

For n ≥ 10 the unprimed minimum is n+2 if n is even or n belongs to {11,13}, and n+3 otherwise. The primed minimum is n+1 when n ≡ 3 modulo 4 and n+2 otherwise.

| n | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 |
|---|---|---|---|---|---|---|---|---|---|---|
| Unprimed | 0 | 3 | 5 | 6 | 6 | 6 | 7 | 8 | 10 | 11 |
| Primed | 0 | 4 | 5 | 5 | 6 | 7 | 7 | 8 | 10 | 12 |

Zero denotes the empty graph. In the stated range of [Conjecture 2.15](https://arxiv.org/pdf/1611.09686#page=11), the unprimed prediction fails exactly at 11 and 13. The primed prediction holds. The counterexample at 11 and local interval approach were previously reported by [iimizu](https://github.com/iimizu/ai-math-results/tree/081c21943da082e82ad87cbbc69c0876baa9e2b9/results/2026-11-27-staircase-s7-11). This proof adapts the [width-eight Lean project](https://github.com/keaton2000/staircase-pebbling-8). It does not assume either earlier result or claim priority.

## Verify the proof

Use Lean 4.19.0 with Lake, a working C toolchain and a POSIX shell. On macOS use the Xcode command line tools. If using elan, install the pinned toolchain with the first command. Run from the directory containing this file.

    elan toolchain install leanprover/lean4:v4.19.0
    lean --version
    sh verify.sh

The script runs lake build AllLengths. No third-party Lean packages, discovery scripts, solvers or precompiled proofs are needed. For a fresh rebuild in an existing checkout run lake clean first. Check for a successful exit and the axiom reports from AllLengths.lean. Use the supplied script so Lake builds and loads the project's native modules.

## Audit the theorem

* [Grid.lean](Grid.lean) defines the region and square-grid adjacency.
* [AllLengths.lean](AllLengths.lean) defines Grid.Can, Grid.feasible and Grid.minimum7 on integer points. Grid.equivalence proves the equivalence with the numbered graph in [Pebble.lean](Pebble.lean) in both directions.
* Grid.allLengths proves the full formula using cost7 in [Upper.lean](Upper.lean). Grid.unprimedFormula and Grid.primedFormula state the simplified answers for n ≥ 10 directly. Grid.classification proves the if-and-only-if statement about exceptions. Grid.exceptions gives their exact minima.
* [PROOF.md](PROOF.md) explains the induction and the role of each computational check.

The finite computations use native_decide. The expected axiom report lists propext, Classical.choice, Lean.ofReduceBool and Quot.sound. This relies on the native compiler and runtime in addition to the kernel. The files contain no admitted lemmas or project-specific axioms.
