# The optimal pebbling numbers of width-seven staircase graphs

**Keaton Botha and GPT 6.3 Astra (AI coauthor)**

[Read the paper](manuscript/Staircase7.pdf) · [Download the publication bundle](Staircase7-Publication.zip) · [Browse the Lean theorems](width-seven/AllLengths.lean) · [Proof guide](width-seven/PROOF.md)

We determine the optimal pebbling numbers of both orientations for every length. For $n \\ge 10$ the results are

| Graph | Condition | Optimal pebbling number |
|---|---|---|
| Unprimed | Even $n$, or $n=11$ or $13$ | $n+2$ |
| Unprimed | All other odd lengths | $n+3$ |
| Primed | $n \\equiv 3 \\pmod 4$ | $n+1$ |
| Primed | All other lengths | $n+2$ |

See the [full table and graph definitions](width-seven/README.md) for lengths below ten. The unprimed graph starts with three vertices and the primed graph starts with four.

The unprimed prediction in [Conjecture 2.15 of Győri, Katona, Papp and Tompkins](https://arxiv.org/pdf/1611.09686#page=11) fails exactly at lengths 11 and 13 in its stated range. The primed prediction holds. We credit [iimizu](https://github.com/iimizu/ai-math-results/releases/tag/v0.1.0) for the length-11 counterexample and the use of relaxed intervals. The length-13 upper bound follows by combining known constructions. The proof establishes optimality and excludes further exceptions. It adapts methods from the [width-eight project](https://github.com/keaton2000/staircase-pebbling-8).

## Verify from a fresh clone

Use Lean 4.19.0 with Lake and a C compiler. On macOS install the Xcode command line tools. With elan installed, run

```sh
git clone https://github.com/keaton2000/staircase-pebbling-7.git
cd staircase-pebbling-7
shasum -a 256 -c Staircase7-Publication.zip.sha256
shasum -a 256 -c SHA256SUMS
elan toolchain install leanprover/lean4:v4.19.0
cd width-seven
lean --version
sh verify.sh
cd ..
```

Skip the installation command if the pinned toolchain is already on PATH. On Linux, sha256sum -c also works for the manifests. The clone includes the expanded sources. Compare the final axiom reports with the [reference log](manuscript/lean-build.log). The formalization uses native_decide and relies on the native evaluation toolchain via Lean.ofReduceBool.

[Grid.allLengths and Grid.classification](width-seven/AllLengths.lean) state the result and the exception classification on the integer lattice. [Upper.lean](width-seven/Upper.lean) defines the formula cost7.

## Independently replay the finite checks

From the repository root with Python 3.9 or later, run

```sh
python3 manuscript/replay.py width-seven > local.csv
diff -u manuscript/replay.csv local.csv
```

The comparison should be silent. The standard-library script checks finite placements, the two-column lower bounds and 664 parameter cases. It shares certificate data with Lean. The induction for arbitrary lengths is proved in Lean.

## Publication files

The [publication ZIP](Staircase7-Publication.zip) includes the [editable Typst source](manuscript/Staircase7.typ), PDF, reference outputs, replay script, checksums and [Lean archive](Staircase7-All-Lengths.zip). For the archive workflow, extract the publication ZIP in an empty directory and follow the [verification guide](manuscript/README.md). The paper explains the AI coauthor credit and contributions.
