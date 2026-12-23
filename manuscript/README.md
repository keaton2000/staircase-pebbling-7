# The optimal pebbling numbers of width-seven staircase graphs

Keaton Botha and GPT 6.3 Astra (AI coauthor) · 22 December 2026

[Paper](Staircase7.pdf) · [Editable Typst source](Staircase7.typ) · [Independent Python replay](replay.py)

Section 11 of the paper describes the verification process and trust assumptions. The PDF and source need no external diagram files. The inner ZIP is the original Lean proof. Its SHA-256 digest is b366274c3919009b09693c87f884615234cd477190f8993db77717ebf9ea8d7a.

## Rebuild the Lean proof

Extract Staircase7-Publication.zip into a fresh directory. From the directory containing SHA256SUMS, use a POSIX shell with a working C toolchain and elan. On macOS install the Xcode command line tools.

    shasum -a 256 -c SHA256SUMS
    elan toolchain install leanprover/lean4:v4.19.0
    unzip Staircase7-All-Lengths.zip
    cd width-seven
    lean --version
    sh verify.sh
    cd ..

On Linux use sha256sum -c SHA256SUMS if shasum is unavailable. Skip the installation command if Lean 4.19.0 and Lake are on PATH. A successful build exits with status zero. Compare the theorem reports with lean-build.log. Native evaluation via Lean.ofReduceBool is part of the trust assumptions. For a repeat clean build run lake clean in width-seven first.

Read width-seven/AllLengths.lean for Grid.allLengths, Grid.unprimedFormula, Grid.primedFormula and Grid.classification. The archive includes a proof guide in width-seven/PROOF.md.

## Replay the finite checks

From the bundle root with the inner archive expanded, use Python 3.9 or newer. No extra packages are required.

    python3 manuscript/replay.py width-seven > local.csv
    diff -u manuscript/replay.csv local.csv

The comparison should be silent. This checks the placements and length-two exclusions before replaying the 512 potential cases and 152 end cases. The script reads the pinned Lean source syntax. It does not invoke Lean or prove the unbounded induction.

## Typeset the manuscript

The supplied version was compiled with Typst 0.15.2 and Libertinus Serif. From the bundle root use

    typst compile manuscript/Staircase7.typ rebuilt.pdf

The timestamps and font versions can affect the exact PDF digest. The manifest applies to the supplied files.
