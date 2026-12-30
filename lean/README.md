<!-- LIVE-LINKS-START -->
**Checked by two separate proof checkers: Lean 4 and nanoda. Statements compared with Comparator.**

**The formalization is partial. Theorems 1–5, the Master Lemma and Corollary 1.1 remain unproved in Lean as stated.** The checks cover selected deductions. Some steps of this paper's own proofs remain assumptions, including the identification of physical modes, boundary traces and energy integrals.

| Check | What it tells the reader | Result |
|---|---|---|
| Lean 4 | The proofs establish the listed conclusions under their stated hypotheses. | passed |
| nanoda | An independent kernel accepts the proof terms. | passed |
| Comparator | The proved theorems match the separately supplied Lean statements. | passed |

Blog & proof news: https://mathpreprints.org/u/davegoel/lean/repo/paper_maxwell_cavity_laws/
<!-- LIVE-LINKS-END -->

# Maxwell cavity laws in Lean

Theorem numbers as in version 1 of the paper.

Lean 4 source: https://github.com/david44hello/paper_maxwell_cavity_laws/tree/main/lean (checked with lake comparator and nanoda 0.4.32).

The following steps in [version 1](https://doi.org/10.5281/zenodo.25769414) illustrate the limits of the checked deductions.

* The Master Lemma needs the physical curl spaces, boundary traces, compact embedding and continuation.
* Theorem 1 needs the reduction to separated modes, the voltage identification and the three-dimensional sharpness construction.
* Corollary 1.1 needs the trapped mode’s trace, Fourier pairing, energy bound and identification of the infinite axial voltage.
* Theorem 2 needs the cylindrical projection of the field and identification of the physical kick integral.
* Theorem 3 needs the wall and volume data and the support flux for the stated geometries.
* Theorem 4 needs the spectral spaces, membership of the axial source and normalized beam currents in the positive space, and the geometric identifications.
* Theorem 5 needs the physical dielectric eigenfields, their trace and grading data, and the common eigenspace normalization.

The empirical and numerical comparisons remain outside this formalization.

The [claim map](CLAIM_MAP.tsv) gives one Lean declaration per deduction. Its final rows describe work outside this formalization. The [guide](WHAT_TO_READ.md) explains the inputs and their relation to the paper. Kernel dependency reports record which axioms the proof terms use. They do not remove the explicit hypotheses.

## Reproduce the checks

Use Lean and Mathlib 4.37.1, Python 3 and a shell with GNU core utilities. With the full repository layout preserved, run the following from this directory.

```sh
./scripts/check.sh
```

The command checks the recorded hashes and declaration list, builds the library, runs [PrintAxioms.lean](PrintAxioms.lean) and compares the reports with the audit. The [statement comparison](COMPARISON.md) runs separately. It uses a separate copy of the mathematical definitions and open statements. Those open statements are outside the solution library.

## Entry points

* [Paper statements](Cavity/Paper/Statements.lean) collect the selected deductions.
* [Definitions](Cavity/Defs/Fields.lean) describe the fields, measures, spectra and assumptions.
* [Proof modules](Cavity/Proofs) contain the arguments.

Copyright (C) Dave Goel 2026–now. All rights reserved for the original Lean files, scripts and documentation. See [LICENSE](../LICENSE).
