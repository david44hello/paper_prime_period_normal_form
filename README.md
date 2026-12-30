# Finite Tests at Each Large Prime Period Decide Whether an Exponentially Scaled Chain's Critical Values All Vanish

**Author:** Dave Goel ([ORCID 0009-0008-7568-1943](https://orcid.org/0009-0008-7568-1943))  
**Version:** `v1` (2026-12-29)  
**Permanent record:** https://mathpreprints.org/PKNVN.XLCXX  
**Preprint (Zenodo, v1):** https://doi.org/10.5281/zenodo.25770105  
**All versions (Zenodo):** https://doi.org/10.5281/zenodo.25770104

## Abstract

We study real analytic nearest-neighbor actions on a cycle of q sites with step t = 2πp/q and positive edge weights, in which the perturbation at each site enters through the product of a common amplitude s and exp(λu), where u is the displacement of that site and λ ≠ 0 is real. With one vertex fixed, the action has a critical value near the undisplaced configuration, and this value is an analytic function of s and of the starting phase. We show that finitely many Taylor coefficients at each large prime period determine whether these critical values vanish at all periods. Let I ⊂ (0, π) be an open interval. Suppose that for every step in I whose reduced denominator is a sufficiently large prime q, and for every starting phase, the critical value vanishes through order N(q) in s, where N(q) → ∞ arbitrarily slowly. Then the critical values vanish identically at every rational step in I, on a common range of amplitudes over each compact subinterval. This follows from a joint analytic normal form. Locally in the step, after an analytic change of the vertex coordinate and subtraction of consecutive differences, each edge is the negative square of the displacement increment times a positive analytic function. No fixed finite order of vanishing suffices, and for λ = 0 the normal form can fail. In the proof we approach each rational step through long tested cycles and obtain a periodic variational equation in the limit. A comparison of its actions for both signs of the amplitude eliminates the resonant terms.

## Lean 4 verification

- **Lean 4 source:** https://github.com/david44hello/paper_prime_period_normal_form/tree/main/lean
- **Scope (full unconditional formalization of version 1):** All 6 numbered main results of version 1 of the paper (Theorem 1.1, Proposition 2.1, Lemma 3.1, Lemma 4.1, Lemma 4.2, and Lemma 4.3), together with 5 companion theorems and 5 introductory example theorems (16 compared declarations in total: 16 unconditional and 0 conditional), are proved unconditionally in Lean 4 (`v4.37.1`) using only Lean's three standard axioms, with no custom axioms, no external results assumed, and no unchecked computations.
- **Independent verification:** Checked by Lean 4, `nanoda`, and `lake comparator` against the independent statement targets in `lean/RegistryChallenge.lean`.
- **Guide and claim map:** See [`lean/README.md`](lean/README.md), [`lean/WHAT_TO_READ.md`](lean/WHAT_TO_READ.md), and [`lean/CLAIM_MAP.tsv`](lean/CLAIM_MAP.tsv), and [the Lean proof page](https://mathpreprints.org/u/davegoel/lean/repo/paper_prime_period_normal_form/) for proof news.

## Contents

- `paper/prime_period_normal_form_v1.pdf`: the paper (v1, 16 pages).
- `paper/prime_period_normal_form_v1.tex`: its LaTeX source.
- `lean/`: full unconditional Lean 4 formalization of version 1 (16 compared declarations, zero external results assumed).
- `LICENSE` and `lean/NOTICE`: terms and third-party notices for the Lean 4 formalization and documentation.
- `SHA256SUMS`: checksums of the files.

## License

- The paper (`paper/`): Copyright (C) Dave Goel 2026–now. All rights reserved.
- Original Lean 4 formalization (`lean/`) and documentation: Copyright (C) Dave Goel 2026–now. All rights reserved. See [`LICENSE`](LICENSE).
- External third-party excerpts identified in [`lean/NOTICE`](lean/NOTICE) retain the upstream licenses specified there (see [`lean/NOTICE`](lean/NOTICE) and `lean/licenses/`).

<!-- TIMESTAMP_PROOFS_START -->
## Cryptographic Timestamp Proofs

Independent RFC 3161 and OpenTimestamps (Bitcoin blockchain) cryptographic timestamp proofs for each public release:

- **`v1`** — [`timestamps/v1/TIMESTAMP_PROOF.md`](https://github.com/david44hello/paper_prime_period_normal_form/blob/main/timestamps/v1/TIMESTAMP_PROOF.md) | signed manifest [`timestamps/v1/SHA256SUMS.txt`](https://github.com/david44hello/paper_prime_period_normal_form/blob/main/timestamps/v1/SHA256SUMS.txt) (3 files: PDF, TeX source, source archive) | RFC 3161 (DigiCert): `2026-12-29 22:05:06 UTC` (verified) | Bitcoin (OpenTimestamps): **Confirmed in Bitcoin block #982218** (`2026-12-29 22:41:59 UTC`)
- **`lean_v1`** — [`timestamps/lean_v1/TIMESTAMP_PROOF.md`](https://github.com/david44hello/paper_prime_period_normal_form/blob/main/timestamps/lean_v1/TIMESTAMP_PROOF.md) | signed manifest [`timestamps/lean_v1/SHA256SUMS.txt`](https://github.com/david44hello/paper_prime_period_normal_form/blob/main/timestamps/lean_v1/SHA256SUMS.txt) (185 files under `lean/`) | RFC 3161 (DigiCert): `2026-12-30 04:29:57 UTC` (verified) | Bitcoin (OpenTimestamps): Pending Bitcoin confirmation (submitted `2026-12-30 04:29 UTC`)

Each proof certifies its own signed `timestamps/<version>/SHA256SUMS.txt` manifest (distinct from any repository root `SHA256SUMS` file), listing the exact files covered by that release timestamp.

*Verify independently:* drag any `.ots` file together with its certified file onto [opentimestamps.org](https://opentimestamps.org), or verify any `.tsr` file with `openssl ts -verify`.
<!-- TIMESTAMP_PROOFS_END -->
