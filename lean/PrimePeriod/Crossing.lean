-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Mathlib
public import PrimePeriod.CrossingBase
public import PrimePeriod.CrossingPeak
public import PrimePeriod.CrossingEnergy
public import PrimePeriod.CrossingComparison
public import PrimePeriod.CrossingLower
public import PrimePeriod.CrossingErrors
public import PrimePeriod.CrossingLocal
public import PrimePeriod.CrossingCosts

@[expose] public section

noncomputable section
open Filter Set MeasureTheory
open scoped Topology NNReal
namespace PrimePeriod.Crossing

/-!
# Cost of a second crossing (Lemma 3.1)

`CrossingBase` states `Lemma31` and proves the two-sign contradiction.
`CrossingComparison` and `CrossingLower` derive the two restrictions from the
analytic estimates singled out below. `CrossingEnergy` proves the action and
transport inequalities used in the deduction.

Independent ingredients for the two constructions include `peakcost`
and `peakcost_one` in `CrossingCosts`, with the frozen integrals, tail bounds
and analytic germ comparisons in `CrossingPeak`, `CrossingErrors` and
`CrossingLocal`. Use `rootCoeff_eq` on the limit in `peakcost` to identify
its coefficient with the one in `past`.
-/

/-- Construct the comparison loops, controlling the rising and
    slow costs at the common normalization (pastcost). -/
def ComparisonGap : Prop :=
  ∀ (μ T : ℝ) (H D : ℝ → ℝ) (N n : ℕ), Profile μ T H N → Offset T H D →
    LargestStrict H D n → 3*N+1 ≤ 4*n → Comparison μ T H D (past μ T H D n) n

/-- Construct the characteristic primitive and establish its
    uniform past estimates and the local clipped-potential estimates. -/
def TransportGap : Prop :=
  ∀ (μ T : ℝ) (H D : ℝ → ℝ) (N n : ℕ), Profile μ T H N → Offset T H D →
    LargestStrict H D n → 3*N+1 ≤ 4*n → LowerEstimates μ T H D (past μ T H D n) n

theorem oneSign_of_estimates (hcmp : ComparisonGap) (htr : TransportGap)
    {μ T : ℝ} {H D : ℝ → ℝ} {N : ℕ} (h : Profile μ T H N) (ho : Offset T H D)
    (hl : LowerBound μ T H D) (hs : HighSequence μ T H D) : OneSign H D N := by
  intro n hn hn'
  apply lower_restrictions h ho hn' hs _ (htr μ T H D N n h ho hn hn')
  exact comparison_gains h.mu_pos h.period_pos (by have := h.large; omega) hl
    (hcmp μ T H D N n h ho hn hn')

/-- Conditional reduction of the full paper statement. Both estimates
    are independent of the two assumed bounds on actions. -/
theorem lemma31_of_estimates (hcmp : ComparisonGap) (htr : TransportGap) : Lemma31 := by
  rintro μ T H D E N h hd he hs ⟨⟨ld,ud⟩,⟨le,ue⟩⟩
  exact incompatible h hs (oneSign_of_estimates hcmp htr h hd ld ud)
    (oneSign_of_estimates hcmp htr h he le ue)

end PrimePeriod.Crossing
end
