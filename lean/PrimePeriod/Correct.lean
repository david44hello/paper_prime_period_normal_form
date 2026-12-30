-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import PrimePeriod.Integral
@[expose] public section
noncomputable section
open Set Filter Topology Finset
open MeasureTheory
namespace PrimePeriod

def correct (c : ℝ → ℝ → ℝ) (μ t z : ℝ) := ∫ r in (0 : ℝ)..z, c t r / μ

private theorem correct_integral_rescale (f : ℝ → ℝ) (z : ℝ) :
    (∫ r in (0 : ℝ)..z, f r) =
      z * ∫ s in (0 : ℝ)..1, f (z * s) := by
  by_cases hz : z = 0
  · simp [hz]
  rw [intervalIntegral.integral_comp_mul_left] <;>
    simp [hz, smul_eq_mul]

theorem correct_analytic (c : ℝ → ℝ → ℝ) (μ t : ℝ)
    (hc : AnalyticAt ℝ (fun p : ℝ × ℝ ↦ c p.1 p.2) (t,0)) :
    AnalyticAt ℝ (fun p : ℝ × ℝ ↦ correct c μ p.1 p.2) (t,0) := by
  have hg : AnalyticAt ℝ (fun p : ℝ × ℝ ↦ c p.1 p.2 / μ) (t, 0) := by
    simp only [div_eq_mul_inv]
    exact hc.mul analyticAt_const
  have heq : ∀ x z : ℝ, correct c μ x z =
      z * ∫ s in (0 : ℝ)..1, c x (z * s) / μ := by
    intro x z
    exact correct_integral_rescale (fun r ↦ c x r / μ) z
  simpa only [heq, sub_zero, zero_add] using analyticAt_integral_snd hg

private theorem correct_derivative_of_measurable
    (c : ℝ → ℝ → ℝ) (μ t z : ℝ) (hμ : μ ≠ 0)
    (hc : ContinuousOn (c t) (uIcc 0 z)) (hz : ContinuousAt (c t) z)
    (hmeas : StronglyMeasurableAtFilter (fun r ↦ c t r / μ) (𝓝 z) volume) :
    HasDerivAt (fun d ↦ correct c μ t (z * Real.exp (μ * d))) (z * c t z) 0 := by
  have hcont : ContinuousOn (fun r ↦ c t r / μ) (uIcc 0 z) :=
    hc.div continuousOn_const (fun _ _ ↦ hμ)
  have hat : ContinuousAt (fun r ↦ c t r / μ) z :=
    hz.div continuousAt_const hμ
  have hF : HasDerivAt (fun x ↦ correct c μ t x) (c t z / μ) z := by
    exact intervalIntegral.integral_hasDerivAt_right
      hcont.intervalIntegrable hmeas hat
  have hinner : HasDerivAt (fun d : ℝ ↦ z * Real.exp (μ * d)) (z * μ) 0 := by
    simpa using (((hasDerivAt_id' (0 : ℝ)).const_mul μ).exp.const_mul z)
  have houter : HasDerivAt (fun x ↦ correct c μ t x) (c t z / μ)
      (z * Real.exp (μ * (0 : ℝ))) := by
    simpa using hF
  have hmul : c t z / μ * (z * μ) = z * c t z := by
    field_simp
  simpa only [Function.comp_def, hmul] using houter.comp (0 : ℝ) hinner

theorem correct_derivative (c : ℝ → ℝ → ℝ) (μ t z : ℝ) (hμ : μ ≠ 0)
    {r : ℝ} (hz : |z| < r) (hc : ∀ x, |x| < r → ContinuousAt (c t) x) :
    HasDerivAt (fun d ↦ correct c μ t (z * Real.exp (μ * d))) (z * c t z) 0 := by
  have hh : ∀ x ∈ Ioo (-r) r, ContinuousAt (c t) x := fun x hx ↦ hc x (abs_lt.mpr hx)
  have hr := (abs_nonneg z).trans_lt hz
  have sub : uIcc 0 z ⊆ Ioo (-r) r :=
    Set.OrdConnected.uIcc_subset (inferInstance : OrdConnected (Ioo (-r) r)) (abs_lt.mp (by simpa using hr : |(0:ℝ)| < r)) (abs_lt.mp hz)
  apply correct_derivative_of_measurable c μ t z hμ
    ((continuousOn_of_forall_continuousAt hh).mono sub) (hc z hz)
  exact ContinuousAt.stronglyMeasurableAtFilter isOpen_Ioo
    (fun x hx ↦ (hh x hx).div continuousAt_const hμ) z (abs_lt.mp hz)
end PrimePeriod
