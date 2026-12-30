# Maxwell's Equations Set Five Hard Limits on Cavities That Accelerate Beams or Hunt Axions

**Author:** Dave Goel ([ORCID 0009-0008-7568-1943](https://orcid.org/0009-0008-7568-1943))  
**Version:** `v1` (2026-12-29)  
**Permanent record:** https://mathpreprints.org/VJRBJ.MVQJX  
**Preprint (Zenodo, v1):** https://doi.org/10.5281/zenodo.25769414  
**All versions (Zenodo):** https://doi.org/10.5281/zenodo.25769413

## Abstract

How well can a metal cavity accelerate a beam, deflect it, detect axion dark matter or store a quantum state? We prove five laws that bound the standard figures of merit over whole classes of shapes. They follow from Maxwell's equations in three dimensions with perfectly conducting walls and passive lossless media. (1) In a periodic accelerating structure with a clear circular vacuum bore, the shunt impedance $R/Q$ per unit length of a synchronous mode has an explicit ceiling, which depends only on the bore radius, the frequency and the particle velocity. At equal parameters, the ceiling for traveling waves is exactly twice the ceiling for real standing waves. (2) For the deflection of ultrarelativistic particles, the field energy that a given kick requires in the bore is least when the electric and the magnetic force contribute equally. Purely electric or purely magnetic deflection has a lower ceiling, by a factor that tends to four as the bore becomes narrow compared with the wavelength. (3) In star-shaped vacuum cavities with $`C^{1,1}`$ or convex walls, we prove explicit trade-offs between wall loss, surface-oxide loss, axion coupling and shunt impedance, and a lower bound for the peak magnetic field on the wall. (4) In every bounded connected Lipschitz vacuum cavity of volume $V$, the axion form factors $`C_n`$ and the mode frequencies $`\omega_n`$ satisfy $`\sum_n C_n/\omega_n^2\le I_{zz}/(4c^2V)`$, where $`I_{zz}`$ is the centroidal moment of inertia about the field axis, and we compute the deficit exactly. (5) In nonmagnetic star-shaped cavities, a homogeneous dielectric layer on the wall, star-shaped about the same center, never lifts the ceiling on the geometric factor that holds for the empty cavity, whereas spheres with a concentric dielectric core can exceed it. Published cavity designs, where they meet the hypotheses, and our finite-element and three-dimensional simulations are consistent with the laws.

## Lean 4 verification

- **Lean 4 source:** https://github.com/david44hello/paper_maxwell_cavity_laws/tree/main/lean
- **Scope (partial formalization of version 1):** The formalization is partial. Theorems 1–5, the Master Lemma, and Corollary 1.1 remain unproved in Lean as stated for physical cavities, and the empirical and numerical comparisons remain outside this formalization. The checks cover selected deductions about the mathematical models of the five laws (332 compared declarations in total: 164 direct and 168 conditional). Some steps of this paper's own proofs remain explicit assumptions—including the identification of physical modes, boundary traces, and energy integrals—and the proof terms use only Lean's standard axioms with no custom axioms.
- **Independent verification:** Checked by Lean 4 (`v4.37.1`), `nanoda`, and `lake comparator` against the separately supplied Lean statements.
- **Guide and claim map:** See [`lean/README.md`](lean/README.md), [`lean/WHAT_TO_READ.md`](lean/WHAT_TO_READ.md), and [`lean/CLAIM_MAP.tsv`](lean/CLAIM_MAP.tsv), and [the Lean proof page](https://mathpreprints.org/u/davegoel/lean/repo/paper_maxwell_cavity_laws/) for proof news.

## Contents

- `paper/maxwell_cavity_laws_v1.pdf`: the paper (v1, 36 pages).
- `paper/maxwell_cavity_laws_v1.tex`: its LaTeX source.
- `paper/fig1_accel_crab.pdf, paper/fig2_reentrant_quantum.pdf, paper/fig3_axion_sumrule.pdf, paper/fig4_dielectric_dichotomy.pdf`: the figures.
- `lean/`: partial Lean 4 formalization of selected deductions from version 1 (332 compared declarations: 164 direct and 168 conditional).
- `LICENSE` and `NOTICE`: terms and third-party dependency notice for the Lean 4 formalization, scripts, and documentation.
- `SHA256SUMS`: checksums of the files.

## License

- The paper (`paper/`): Copyright (C) Dave Goel 2026–now. All rights reserved.
- Original Lean 4 formalization (`lean/`), verification scripts, and documentation: Copyright (C) Dave Goel 2026–now. All rights reserved. See [`LICENSE`](LICENSE).
- Third-party dependencies (Lean 4 and Mathlib) retain their own terms; see [`NOTICE`](NOTICE).

<!-- TIMESTAMP_PROOFS_START -->
## Cryptographic Timestamp Proofs

Independent RFC 3161 and OpenTimestamps (Bitcoin blockchain) cryptographic timestamp proofs for each public release:

- **`v1`** — [`timestamps/v1/TIMESTAMP_PROOF.md`](https://github.com/david44hello/paper_maxwell_cavity_laws/blob/main/timestamps/v1/TIMESTAMP_PROOF.md) | signed manifest [`timestamps/v1/SHA256SUMS.txt`](https://github.com/david44hello/paper_maxwell_cavity_laws/blob/main/timestamps/v1/SHA256SUMS.txt) (3 files: PDF, TeX source, source archive) | RFC 3161 (DigiCert): `2026-12-29 21:35:10 UTC` (verified) | Bitcoin (OpenTimestamps): **Confirmed in Bitcoin block #982216** (`2026-12-29 22:15:06 UTC`)
- **`lean_v1`** — [`timestamps/lean_v1/TIMESTAMP_PROOF.md`](https://github.com/david44hello/paper_maxwell_cavity_laws/blob/main/timestamps/lean_v1/TIMESTAMP_PROOF.md) | signed manifest [`timestamps/lean_v1/SHA256SUMS.txt`](https://github.com/david44hello/paper_maxwell_cavity_laws/blob/main/timestamps/lean_v1/SHA256SUMS.txt) (77 files under `lean/`) | RFC 3161 (DigiCert): `2026-12-30 04:36:27 UTC` (verified) | Bitcoin (OpenTimestamps): Pending Bitcoin confirmation (submitted `2026-12-30 04:36 UTC`)

Each proof certifies its own signed `timestamps/<version>/SHA256SUMS.txt` manifest (distinct from any repository root `SHA256SUMS` file), listing the exact files covered by that release timestamp.

*Verify independently:* drag any `.ots` file together with its certified file onto [opentimestamps.org](https://opentimestamps.org), or verify any `.tsr` file with `openssl ts -verify`.
<!-- TIMESTAMP_PROOFS_END -->
