# Reading the proof

Theorem numbers as in version 1 of the paper. The [claim map](CLAIM_MAP.tsv) pairs printed results with their fully qualified Lean names. The [standalone statements](RegistryChallenge.lean) import Mathlib and give the relevant definitions. [RegistrySolution.lean](RegistrySolution.lean) imports the complete proofs.

## Theorem 1.1

In [Action.lean](PrimePeriod/Action.lean) the cycle has positions from zero through q. The first and last positions represent one vertex. The action sums over the q edges. Under the anchor constraint both endpoint displacements are zero. The other partial derivatives vanish. Dividing the derivatives in amplitude by factorials would give the Taylor coefficients, so the tests can use the derivatives directly.

The existence in the test predicate `Through` imposes no extra regularity assumption on the edge. At each base point, `Admissible` requires joint analyticity and local 2π-periodicity in phase. At zero amplitude the expansion in excess starts with a strictly negative quadratic term. Under these conditions `anchored_branch` proves joint analyticity in phase and amplitude of the configuration and its value, and uniqueness of the germ through zero displacement on the finite cycle.

[AnchorJets.lean](PrimePeriod/AnchorJets.lean) proves the restricted Hessian is invertible, solves the critical equations jointly near the anchor, and shows the missing stationarity equation holds through the tested orders. [Approach.lean](PrimePeriod/Approach.lean) rounds strictly upwards along an arbitrary unbounded selection of primes. In [Tests.lean](PrimePeriod/Tests.lean), this supplies the sequences approaching every reduced step from above, with bounded denominator times gap and both denominators and orders tending to infinity.

The [induction](PrimePeriod/Induction.lean) removes the odd diagonal coefficient, changes the vertex coordinate and removes the even diagonal coefficient. Before the coordinate change, [Drift.lean](PrimePeriod/Drift.lean) adjusts the product of stiffness and drift by a phase-independent constant to give the drift zero mean. At the first order the derivative of the odd endpoint subtraction contributes to the new drift. [Potential.lean](PrimePeriod/Potential.lean) retains that term. [JetLadder.lean](PrimePeriod/JetLadder.lean) normalizes the translations and proves stabilization of the coefficients.

[ConvergeBridge.lean](PrimePeriod/ConvergeBridge.lean) turns the real centered coefficients into an analytic solution. The bounds first hold off the real step axis. [ConvergeDisk.lean](PrimePeriod/ConvergeDisk.lean) uses a maximum principle estimate to remove the singular factor. [CycleLimit.lean](PrimePeriod/CycleLimit.lean) proves that every Taylor coefficient of the diagonal sum vanishes. Analytic continuation gives the identity on a common interval.

The forward endpoint of every changed edge has phase y + t + d and amplitude multiplied by exp(μd). [Preparation.lean](PrimePeriod/Preparation.lean) and [Correction.lean](PrimePeriod/Correction.lean) remove the diagonal and linear terms. [Square.lean](PrimePeriod/Square.lean) proves joint division and positivity. [Vanishing.lean](PrimePeriod/Vanishing.lean) obtains the uniform anchored branch and its zero value. The same argument gives necessity of the tests.

## Examples in the introduction

[FirstOrder.lean](PrimePeriod/FirstOrder.lean) evaluates the third cosine mode by a finite geometric sum. The theorem `through_one_of_gt_three` covers every reduced denominator greater than three. The comparison target `prime_first_order` specializes it to primes. At period three and step two pi over three the amplitude derivative of the total anchored critical value at zero is three times the cosine of three times the starting phase.

[FixedOrder.lean](PrimePeriod/FixedOrder.lean) treats the edge −d²/2 + z^(m+1). It lifts the linear-potential branch with exponent (m+1)μ by substituting s^(m+1) for the amplitude. For this edge the critical value vanishes through order m, and on a cycle of positive length q the Taylor coefficient of degree m + 1 is q. [ZeroExponent.lean](PrimePeriod/ZeroExponent.lean) uses the edge −d²/2 + zd at exponent zero. Its anchored value vanishes on every cycle, yet the normal form fails on every nonempty open step set in (0, π).

## The variational argument

In Proposition 2.1 the formal displacement starts in positive degree and vanishes at the anchor. The momentum of the negated integrand has zero constant term. The variable used in [Rigidity.lean](PrimePeriod/Rigidity.lean) is that momentum divided by the formal amplitude. The series called `value` is twice the original action density divided by the square of the amplitude. These operations preserve the zero-action condition. [RigidityProof.lean](PrimePeriod/RigidityProof.lean) combines the analytic shooting, continuation, straightening and comparison results.

[Lemma 3.1](PrimePeriod/Cost.lean) takes positive exponent and period and a nonnegative, nonzero analytic periodic profile. Its largest zero order is 2N with N at least five. Both continuous periodic offsets are analytic off the zeros, with one-sided analytic germs at the zeros. At each zero the offsets are nonnegative and their sum is positive. The two sequences of periodic Lipschitz loops are quantified separately. The derivative is used almost everywhere in the integral. [CrossingRise.lean](PrimePeriod/CrossingRise.lean) constructs comparison loops. [CrossingPast.lean](PrimePeriod/CrossingPast.lean) estimates the costs retained by the lower bound. The order restrictions for opposite signs contradict each other.

## Passage to the limit and analytic division

[Primitive.lean](PrimePeriod/Primitive.lean) proves Lemma 4.1 by averaging blocks of the limiting period. As the cycle lengths tend to infinity, the steps approach from above and length times step gap stays bounded. The differences are divided by that gap and the fitting error tends to zero uniformly over the cycle. Both orientations give convergence of the centered lists to samples of the mean-zero periodic primitive of the orbit projection. The proof also derives the zero mean of the forcing.

Lemma 4.2 assumes reduced steps as in `ReducedSteps`, scaled finite stationary data and uniform convergence in phase of every divided Taylor coefficient to an analytic 2π-periodic coefficient. The model has positive analytic stiffness. Its shifted drift and potential have the analytic germs specified in `Model.Hypotheses` and vanish at zero amplitude. These conditions are intermediate hypotheses.

[Applications.lean](PrimePeriod/Applications.lean) proves `tested_application` from the data of Theorem 1.1 and the sequence tests for any stage of the analytic changes and any starting phase. [ResonanceStep.lean](PrimePeriod/ResonanceStep.lean) discards a finite prefix so that the tests hold at every retained step in the interval. Write ν for the positive gap between a retained step and the limiting step. For any β > 0, set s = ν^β r and d = νv. The divided edge evaluates the changed edge at phase x + u and amplitude s exp(μu), then divides the result by ν².

[JetScaled.lean](PrimePeriod/JetScaled.lean) constructs the finite data, including the base stiffness conditions and the stationarity and action equations through the tested orders. The comparison statement requires each fixed positive-degree anchor displacement coefficient to tend to zero. The proof of `Samples.anchor_limit` in [JetRows.lean](PrimePeriod/JetRows.lean) bounds the absolute value at degree j by a constant times (ν^β)^j for all sufficiently large indices. Under the induction's vanishing assumptions [ScaledLimits.lean](PrimePeriod/ScaledLimits.lean) proves the Taylor convergence for the odd and even scalings. [Passage.lean](PrimePeriod/Passage.lean) inverts the momentum relation before averaging. Along the limiting rational orbit the effective stiffness is the harmonic mean, while the drift and potential use arithmetic means.

[Division.lean](PrimePeriod/Division.lean) proves Lemma 4.3, including the removal of poles at rational steps and convergence of the Fourier series. [ParamDivision.lean](PrimePeriod/ParamDivision.lean) handles the extra amplitude parameter used for the final diagonal identity.

## Verification and sources

The comments above the theorems in the comparison file summarize their hypotheses. Library comments, including file introductions, are short descriptions and may omit hypotheses. The Lean declarations give the precise statements.

Comparator checks agreement between the independent Lean statements and the proved declarations. The correspondence with the mathematical text requires a separate reading. [PrintAxioms.lean](PrintAxioms.lean) lists the same 16 targets as the [axiom audit](AUDIT.md), including the five results about the introductory examples.

The standard command in the [README](README.md) uses Lean 4.37.1 and the bundled nanoda 0.4.31. The Lean kernel checks the solutions. The independent checker nanoda verifies the exported proof terms. The open bodies of the independent statements are excluded from the solution.

The sources use Mathlib and the external excerpts identified in [NOTICE](NOTICE). The excerpts contain proofs. There are no cited results left as hypotheses. The original work and the excerpts retain their respective terms under [LICENSE](../LICENSE).
