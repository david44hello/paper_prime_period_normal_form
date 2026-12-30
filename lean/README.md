<!-- LIVE-LINKS-START -->
**Checked by two separate proof checkers: Lean 4 and nanoda. Statements compared with Comparator.**
All main theorems of the paper are proved using only Lean's three standard axioms, with no external results assumed.

| Check | What it tells the reader | Result |
| --- | --- | --- |
| Lean 4 | The kernel accepts the proofs. | Passed |
| nanoda | An independent checker accepts the exported proofs. | Passed |
| Comparator | The proved theorems match the separately stated Lean declarations. | Passed |

Blog & proof news: https://mathpreprints.org/u/davegoel/lean/repo/paper_prime_period_normal_form/
<!-- LIVE-LINKS-END -->

# Finite Tests at Each Large Prime Period Decide Whether an Exponentially Scaled Chain's Critical Values All Vanish

The critical values in the title belong to the anchored stationary branch through zero displacement.

Theorem numbers as in version 1 of the paper.

The paper's link is on the [front page of this repository](https://github.com/david44hello/paper_prime_period_normal_form).

The [claim map](CLAIM_MAP.tsv) lists 16 proved declarations. They cover all six numbered results, five related statements and the three introductory examples. All 16 proofs use only Lean's three standard axioms. There are no custom axioms and no unchecked computations. The [statement file](RegistryChallenge.lean) gives all 16 comparison targets.

Theorem 1.1 concerns a nonempty open interval of steps in (0, π), a nonzero real exponent and a jointly analytic edge with phase period 2π. At zero excess and amplitude the value and excess derivative vanish, and the second excess derivative is strictly negative. The tests concern the analytic stationary branch through zero displacement with one vertex fixed. The table uses the hypotheses of each numbered result.

| Paper | What is proved |
| --- | --- |
| Theorem 1.1 | Suppose that at each sufficiently large prime denominator the tests pass for every reduced step in the interval and every phase, through orders tending to infinity. Then a joint analytic normal form exists locally in the step and, on each compact subset of the interval, one amplitude range gives zero critical value at all rational steps and phases. |
| Proposition 2.1 | Take a positive period, nonzero exponent, positive analytic periodic weight and analytic periodic drift and potential of mean zero. If a dense set of anchors admits formal periodic stationary loops of zero action with zero constant displacement coefficient and displacement zero at the anchor, the drift and potential vanish. |
| Lemma 3.1 | For positive exponent and period, assume the profile and offset hypotheses of Lemma 3.1. The two actions cannot both be bounded below on periodic Lipschitz loops and each admit a sequence of such loops of bounded cost whose exponential weights tend uniformly to infinity. |
| Lemma 4.1 | On the closing cycles of Lemma 4.1 approaching from above with bounded length times gap, divide forward or backward differences by the gap. If these fit samples of a continuous 2π-periodic forcing with uniformly vanishing error, the centered lists converge uniformly to samples of the mean-zero primitive of the orbit projection of that forcing. |
| Lemma 4.2 | Under the reduced-step and model hypotheses, finite stationary data whose anchor coefficients tend to zero and uniform convergence of the divided Taylor coefficients give a formal periodic solution of the effective variational equation. It has zero action and vanishes at the chosen phase. |
| Lemma 4.3 | For a jointly analytic function of phase period 2π on an open set of steps in (0, π), zero cyclic means at all reduced rational steps and phases give a jointly analytic periodic solution of the difference equation with zero phase mean. |

Under the same edge and interval hypotheses, both conclusions of Theorem 1.1 also hold for the general sequence tests or for any unbounded selection of prime denominators with the same tests and growing orders on that selection. Two further statements cover necessity of the tests and joint analyticity of the anchored branch and its value, with uniqueness of the germ on the cycle.

The theorem `tested_application` starts from the data of Theorem 1.1 and the sequence tests. For each reduced step in the interval, each phase and each positive scaling exponent, it supplies the finite stationary data used in Lemma 4.2 on a sequence inside the interval. It allows any analytic periodic vertex change and endpoint subtraction that vanish at zero amplitude. Theorem 1.1 assumes no such stationary data.

Five comparison targets cover the introductory examples. They compute the first derivative at zero for the third Fourier mode, show why no fixed finite testing order suffices and give an edge whose anchored values vanish without a normal form at exponent zero.

## How to verify

Install Lean with elan, Git, Python 3 and a POSIX environment with Bash and sha256sum. From this folder run

```sh
./scripts/check.sh
```

This builds the solution with Lean 4.37.1 and checks the [axiom audit](AUDIT.md) against the claim map. The final line is `PASS. Lean build and axiom audit.`

For the comparison with the separately stated theorems, use Linux with bubblewrap and put the toolchain binaries, including `nanoda_bin`, on the search path. From this folder run

```sh
PATH="$(lean --print-prefix)/bin:$PATH" lake --no-cache comparator
```

The success message is `Your solution is okay!` See the [proof guide](WHAT_TO_READ.md) for the correspondence with the paper, including the hypotheses used in the limiting argument. The open proof bodies in the comparison file are statement templates. The solution imports the proofs in [PrimePeriod.lean](PrimePeriod.lean).

Copyright (C) Dave Goel 2026–now. All rights reserved for the new Lean work and documentation. See [LICENSE](../LICENSE) and the [third-party notices](NOTICE).
