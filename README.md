# Finite Tests at Each Large Prime Period Decide Whether an Exponentially Scaled Chain's Critical Values All Vanish

**Author:** Dave Goel ([ORCID 0009-0008-7568-1943](https://orcid.org/0009-0008-7568-1943))  
**Version:** `v1` (2026-12-29)  
**Permanent record:** https://mathpreprints.org/PKNVN.XLCXX  
**Preprint (Zenodo, v1):** https://doi.org/10.5281/zenodo.25770105  
**All versions (Zenodo):** https://doi.org/10.5281/zenodo.25770104

## Abstract

We study real analytic nearest-neighbor actions on a cycle of q sites with step t = 2πp/q and positive edge weights, in which the perturbation at each site enters through the product of a common amplitude s and exp(λu), where u is the displacement of that site and λ ≠ 0 is real. With one vertex fixed, the action has a critical value near the undisplaced configuration, and this value is an analytic function of s and of the starting phase. We show that finitely many Taylor coefficients at each large prime period determine whether these critical values vanish at all periods. Let I ⊂ (0, π) be an open interval. Suppose that for every step in I whose reduced denominator is a sufficiently large prime q, and for every starting phase, the critical value vanishes through order N(q) in s, where N(q) → ∞ arbitrarily slowly. Then the critical values vanish identically at every rational step in I, on a common range of amplitudes over each compact subinterval. This follows from a joint analytic normal form. Locally in the step, after an analytic change of the vertex coordinate and subtraction of consecutive differences, each edge is the negative square of the displacement increment times a positive analytic function. No fixed finite order of vanishing suffices, and for λ = 0 the normal form can fail. In the proof we approach each rational step through long tested cycles and obtain a periodic variational equation in the limit. A comparison of its actions for both signs of the amplitude eliminates the resonant terms.

## Contents

- `paper/prime_period_normal_form_v1.pdf`: the paper (v1, 16 pages).
- `paper/prime_period_normal_form_v1.tex`: its LaTeX source.
- `SHA256SUMS`: checksums of the files.

## License

- The paper (`paper/`): Copyright (C) Dave Goel 2026–now. All rights reserved.

<!-- TIMESTAMP_PROOFS_START -->
## Cryptographic Timestamp Proofs

Independent RFC 3161 and OpenTimestamps (Bitcoin blockchain) cryptographic timestamp proofs for each public release:

- **`v1`** — [`timestamps/v1/TIMESTAMP_PROOF.md`](timestamps/v1/TIMESTAMP_PROOF.md) | signed manifest [`timestamps/v1/SHA256SUMS.txt`](timestamps/v1/SHA256SUMS.txt) (3 files: PDF, TeX source, source archive) | RFC 3161 (DigiCert): `2026-12-29 22:05:06 UTC` (verified) | Bitcoin (OpenTimestamps): **Confirmed in Bitcoin block #982218** (`2026-12-29 22:41:59 UTC`)

Each proof certifies its own signed `timestamps/<version>/SHA256SUMS.txt` manifest (distinct from any repository root `SHA256SUMS` file), listing the exact files covered by that release timestamp.

*Verify independently:* drag any `.ots` file together with its certified file onto [opentimestamps.org](https://opentimestamps.org), or verify any `.tsr` file with `openssl ts -verify`.
<!-- TIMESTAMP_PROOFS_END -->
