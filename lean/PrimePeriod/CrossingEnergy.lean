-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Mathlib
public import PrimePeriod.CrossingPeak

@[expose] public section

noncomputable section
open Filter Set MeasureTheory
open scoped Topology NNReal
namespace PrimePeriod.Crossing

variable {μ T : ℝ} {H D v : ℝ → ℝ}

theorem density_integrable (hH : Continuous H) (hD : Continuous D) (hv : Loop T v)
    (μ : ℝ) : IntervalIntegrable (density μ H D v) volume 0 T := by
  obtain ⟨K, hk⟩ := hv.2
  have hy : LipschitzWith (1+K) (Y v) := LipschitzWith.id.add hk
  have hm : Continuous (M μ v) := (continuous_const.mul hk.continuous).rexp
  have hh := hm.mul (hH.comp hy.continuous).sqrt
  have hd := hm.mul (hD.comp hy.continuous)
  have hb := (((continuous_const (y := ((↑(1+K : ℝ≥0)) : ℝ))).add hh.abs).pow 2).div_const 2
  apply ((hb.add hd.abs).intervalIntegrable 0 T).mono_fun'
  · apply Measurable.aestronglyMeasurable
    exact ((((measurable_deriv (Y v)).sub hh.measurable).pow_const 2).div_const 2).add hd.measurable
  · filter_upwards with x
    unfold density L
    refine (norm_add_le _ _).trans (add_le_add ?_ (le_of_eq (Real.norm_eq_abs _)))
    rw [Real.norm_of_nonneg (by positivity)]
    apply div_le_div_of_nonneg_right _ (by norm_num)
    rw [← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) ((abs_sub _ _).trans
      (add_le_add (by simpa only [Real.norm_eq_abs] using
        (norm_deriv_le_of_lipschitz (x₀ := x) hy)) le_rfl)) 2

def V (m h D g : ℝ) := m*D - m*h*g - g^2/2

theorem complete_square (p m h D g : ℝ) :
    L p m h D = p*g + V m h D g + (p-m*h-g)^2/2 := by
  unfold L V
  ring

theorem lowercost (p m h D g : ℝ) : p*g + V m h D g ≤ L p m h D := by
  rw [complete_square p m h D g]
  exact le_add_of_nonneg_right (by positivity)

theorem strict_blend {m h D g₀ χ : ℝ} (hm : 0 < m) (hh : 0 ≤ h) (hd : 0 < D)
    (hχ : χ ∈ Icc (0:ℝ) 1) (hg : -m*h ≤ g₀) (hg' : g₀ ≤ 0) :
    0 ≤ V m h D (χ * peak m h D + (1-χ)*g₀) := by
  have hzero : V m h D (peak m h D) = 0 := by
    unfold V peak
    nlinarith [q_sq hm hd h]
  have hb : 0 ≤ V m h D g₀ := by
    unfold V
    nlinarith [mul_nonpos_of_nonneg_of_nonpos (mul_nonneg hm.le hh) hg',
      mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hg) hg', mul_pos hm hd]
  have hc := sub_nonneg.mpr hχ.2
  have he : V m h D (χ * peak m h D + (1-χ)*g₀) =
      χ * V m h D (peak m h D) + (1-χ)*V m h D g₀ +
      χ*(1-χ)*(peak m h D-g₀)^2/2 := by unfold V; ring
  rw [he, hzero]
  have := hχ.1
  positivity

theorem clipped_gain {m h D k f B : ℝ} (hk : 0 ≤ k) (hf : B ≤ f) (hB : 0 ≤ B)
    (hf' : k*f ≤ m*h) :
    m*D + m*h*k*B/2 ≤ V m h D (-k*f) := by
  have hh := mul_nonneg hk (hB.trans hf)
  have h1 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hf hk) (hh.trans hf')
  have h2 := mul_le_mul_of_nonneg_right hf' hh
  unfold V
  nlinarith

theorem slow_gain (m h D : ℝ) : V m h D (-m*h) = m*D + m^2*h^2/2 := by
  unfold V
  ring

/-- Write F(x,y) = W(y,exp(μ(y-x))). This form of the transport equation
    makes the characteristic direction and the correction for time explicit. -/
structure Transfer (μ T : ℝ) (g U : ℝ → ℝ → ℝ) (F : ℝ × ℝ → ℝ) : Prop where
  smooth : ContDiff ℝ 1 F
  periodic : ∀ x y, F (x+T,y+T) = F (x,y)
  equation : ∀ x y p, fderiv ℝ F (x,y) (1,p) =
    p * g y (Real.exp (μ*(y-x))) - U y (Real.exp (μ*(y-x)))

variable {g U : ℝ → ℝ → ℝ} {F : ℝ × ℝ → ℝ}

theorem transfer_deriv (ht : Transfer μ T g U F) (hv : Loop T v) :
    let w := fun x => F (x,Y v x)
    AbsolutelyContinuousOnInterval w 0 T ∧ w T = w 0 ∧
    ∀ᵐ x : ℝ, deriv w x = deriv (Y v) x * g (Y v x) (M μ v x) - U (Y v x) (M μ v x) := by
  obtain ⟨K, hk⟩ := hv.2
  have hy : LipschitzWith (1+K) (Y v) := LipschitzWith.id.add hk
  have hc := ht.smooth.locallyLipschitz.comp (LipschitzWith.id.prodMk hy).locallyLipschitz
  obtain ⟨_, hl⟩ := hc.locallyLipschitzOn.exists_lipschitzOnWith_of_compact
    (isCompact_uIcc (a := (0 : ℝ)) (b := T))
  refine ⟨hl.absolutelyContinuousOnInterval, ?_, ?_⟩
  · have hvT : v T = v 0 := by simpa using hv.1 0
    simpa [Y, hvT, add_comm T] using ht.periodic 0 (v 0)
  · filter_upwards [hy.ae_differentiableAt_real] with x hx
    have hd := ((ht.smooth.differentiable one_ne_zero (x,Y v x)).hasFDerivAt.comp_hasDerivAt
      (f := fun z => (z,Y v z)) x ((hasDerivAt_id' x).prodMk hx.hasDerivAt)).deriv
    exact hd.trans (by simpa [Y, M] using ht.equation x (Y v x) (deriv (Y v) x))

theorem transfercost (ht : Transfer μ T g U F) (hv : Loop T v)
    (hi : IntervalIntegrable (fun x => U (Y v x) (M μ v x)) volume 0 T) :
    (∫ x in (0:ℝ)..T, deriv (Y v) x * g (Y v x) (M μ v x)) =
      ∫ x in (0:ℝ)..T, U (Y v x) (M μ v x) := by
  obtain ⟨hw, hp, he⟩ := transfer_deriv ht hv
  change F (T,Y v T) = F (0,Y v 0) at hp
  have hc := intervalIntegral.integral_add hw.intervalIntegrable_deriv hi
  rw [hw.integral_deriv_eq_sub, hp, sub_self, zero_add] at hc
  rw [← hc]
  apply intervalIntegral.integral_congr_ae
  filter_upwards [he] with x hx _
  exact (sub_eq_iff_eq_add.mp hx.symm)

/-- A uniform pointwise bound following transport gives a genuine lower
    bound for the action, with no smoothness assumption on the loop. -/
theorem action_ge (ht : Transfer μ T g U F) (hT : 0 < T)
    (hH : Continuous H) (hD : Continuous D) (hv : Loop T v) {B : ℝ}
    (hb : ∀ x ∈ Icc 0 T, B ≤ U (Y v x) (M μ v x) +
      V (M μ v x) (Real.sqrt (H (Y v x))) (D (Y v x)) (g (Y v x) (M μ v x))) :
    T * B ≤ action μ T H D v := by
  obtain ⟨hw, hp, he⟩ := transfer_deriv ht hv
  change F (T,Y v T) = F (0,Y v 0) at hp
  have hc : IntervalIntegrable (fun _ => B) volume 0 T := intervalIntegrable_const
  have hle := intervalIntegral.integral_mono_ae_restrict hT.le
    (hw.intervalIntegrable_deriv.add hc) (density_integrable hH hD hv μ)
  rw [intervalIntegral.integral_add hw.intervalIntegrable_deriv hc, hw.integral_deriv_eq_sub,
      hp, sub_self, zero_add, intervalIntegral.integral_const, sub_zero, smul_eq_mul] at hle
  apply hle
  filter_upwards [ae_restrict_of_ae he, ae_restrict_mem measurableSet_Icc] with x hx hx'
  simp only [hx, density]
  linarith [hb x hx', lowercost (deriv (Y v) x) (M μ v x) (Real.sqrt (H (Y v x)))
    (D (Y v x)) (g (Y v x) (M μ v x))]

theorem no_high_sequence (ht : Transfer μ T g U F) (hT : 0 < T)
    (hH : Continuous H) (hD : Continuous D)
    (hb : ∀ B : ℝ, ∀ᶠ m in atTop, ∀ y, B ≤ U y m +
      V m (Real.sqrt (H y)) (D y) (g y m)) : ¬HighSequence μ T H D := by
  rintro ⟨v,C,hv,hmin,hmax⟩
  obtain ⟨R,hR⟩ := eventually_atTop.1 (hb ((C+1)/T))
  obtain ⟨k,hk⟩ := (hmin R).exists
  have hle := (action_ge ht hT hH hD (hv k) (B := (C+1)/T)
    (fun x hx => hR _ (hk x hx) _)).trans (hmax k)
  rw [mul_div_cancel₀ _ hT.ne'] at hle
  linarith

end PrimePeriod.Crossing
end
