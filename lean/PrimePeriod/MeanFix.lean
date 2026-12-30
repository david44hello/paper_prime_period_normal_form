-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Mathlib
@[expose] public section
noncomputable section
open Set Filter Topology Finset
namespace PrimePeriod
open MeasureTheory

def driftFix (D k : ℝ → ℝ) (μ : ℝ) :=
  (∫ y in (0:ℝ)..2*Real.pi, D y) / (μ * ∫ y in (0:ℝ)..2*Real.pi, (k y)⁻¹)

theorem mass_pos {k : ℝ → ℝ} (hk : Continuous k) (hp : ∀ x, 0 < k x) :
    0 < ∫ y in (0 : ℝ)..2 * Real.pi, (k y)⁻¹ := by
  have hab : (0 : ℝ) < 2 * Real.pi := by positivity
  have hi : Continuous (fun y => (k y)⁻¹) :=
    hk.inv₀ (fun y => (hp y).ne')
  have hki : IntervalIntegrable (fun y => (k y)⁻¹) volume 0 (2 * Real.pi) :=
    hi.intervalIntegrable _ _
  have hn : (Set.Icc (0 : ℝ) (2 * Real.pi)).Nonempty :=
    ⟨0, le_rfl, hab.le⟩
  obtain ⟨x, hx, hmin⟩ := isCompact_Icc.exists_isMinOn hn hi.continuousOn
  have hpos : 0 < ∫ y in (0 : ℝ)..2 * Real.pi, (k y)⁻¹ := by
    calc
      0 < ∫ _y in (0 : ℝ)..2 * Real.pi, (k x)⁻¹ := by
        rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul]
        exact mul_pos hab (inv_pos.mpr (hp x))
      _ ≤ ∫ y in (0 : ℝ)..2 * Real.pi, (k y)⁻¹ := by
        apply intervalIntegral.integral_mono_on hab.le
          (continuous_const.intervalIntegrable _ _) hki
        intro y hy
        exact hmin hy
  exact hpos

theorem drift_zero_mean {D k : ℝ → ℝ} {μ : ℝ}
    (hc : Continuous D) (hk : Continuous k) (hp : ∀ x, 0 < k x) (hμ : μ ≠ 0) :
    (∫ y in (0:ℝ)..2*Real.pi, D y - μ * driftFix D k μ * (k y)⁻¹) = 0 := by
  have hpos := mass_pos hk hp
  have hi : Continuous (fun y => (k y)⁻¹) := hk.inv₀ (fun y => (hp y).ne')
  have hki : IntervalIntegrable (fun y => (k y)⁻¹) volume 0 (2 * Real.pi) :=
    hi.intervalIntegrable _ _
  have hsub : IntervalIntegrable
      (fun y => μ * driftFix D k μ * (k y)⁻¹) volume 0 (2 * Real.pi) :=
    (continuous_const.mul hi).intervalIntegrable _ _
  rw [intervalIntegral.integral_sub (hc.intervalIntegrable _ _) hsub,
    intervalIntegral.integral_const_mul]
  unfold driftFix
  field_simp [hμ, hpos.ne'] <;> ring

end PrimePeriod
