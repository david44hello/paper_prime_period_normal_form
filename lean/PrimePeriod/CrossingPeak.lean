-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Mathlib
public import PrimePeriod.CrossingBase

@[expose] public section

noncomputable section
open Filter Set MeasureTheory
open scoped Topology NNReal
namespace PrimePeriod.Crossing

/-! Pointwise cost identities at a strict zero and the two frozen integrals. -/

def q (m h D : ℝ) := Real.sqrt ((m*h)^2 + 2*m*D)
def peak (m h D : ℝ) := q m h D - m*h
def logPeak (m h D : ℝ) := peak m h D ^ 2 / (2*q m h D)
def beta (d : ℕ) : ℝ := ((d : ℝ)-1)/(2*d)
def frozen (d : ℕ) (A D R s : ℝ) := peak R (A*|s|^d) D
def coeff (d : ℕ) (A D : ℝ) := ∫ s : ℝ, frozen d A D 1 s

variable {m h D A R : ℝ} {d : ℕ}

theorem q_pos (hm : 0 < m) (hD : 0 < D) (h : ℝ) : 0 < q m h D := by
  unfold q
  positivity

theorem q_sq (hm : 0 < m) (hD : 0 < D) (h : ℝ) :
    q m h D ^ 2 = (m*h)^2 + 2*m*D := Real.sq_sqrt (by positivity)

theorem peak_pos (hm : 0 < m) (hD : 0 < D) (h : ℝ) : 0 < peak m h D := by
  unfold peak
  nlinarith [q_sq hm hD h, q_pos hm hD h, mul_pos hm hD]

theorem peak_balance (hm : 0 < m) (hD : 0 < D) (h : ℝ) :
    peak m h D * (q m h D + m*h) = 2*m*D := by
  unfold peak
  nlinarith [q_sq hm hD h]

theorem peak_rational (hm : 0 < m) (hh : 0 ≤ h) (hD : 0 < D) :
    peak m h D = 2*m*D / (q m h D + m*h) :=
  (eq_div_iff (add_pos_of_pos_of_nonneg (q_pos hm hD h) (mul_nonneg hm.le hh)).ne').mpr
    (peak_balance hm hD h)

theorem cost_difference (hm : 0 < m) (hD : 0 < D) (p h : ℝ) :
    L p m h D - p*peak m h D = (p-q m h D)^2 / 2 := by
  unfold L peak
  linear_combination -1/2 * q_sq hm hD h

theorem peak_lower (hm : 0 < m) (hD : 0 < D) (p h : ℝ) :
    p*peak m h D ≤ L p m h D := by
  rw [← sub_nonneg, cost_difference hm hD]
  positivity

theorem cost_at_q (hm : 0 < m) (hD : 0 < D) (h : ℝ) :
    L (q m h D) m h D / q m h D = peak m h D := by
  apply (div_eq_iff (q_pos hm hD h).ne').mpr
  nlinarith [cost_difference hm hD (q m h D) h]

theorem hasDerivAt_peak (hm : 0 < m) (hD : 0 < D) (h : ℝ) :
    HasDerivAt (fun r => peak r h D) (logPeak m h D / m) m := by
  have hd := (hasDerivAt_id' m).mul_const h
  have he := (((hd.pow 2).add (((hasDerivAt_id' m).const_mul 2).mul_const D)).sqrt
    (show (m*h)^2+2*m*D ≠ 0 by positivity)).sub hd
  convert he using 1 <;> try rfl
  unfold logPeak peak
  change (q m h D - m*h)^2 / (2*q m h D) / m =
    (↑(2 : ℕ) * (m*h)^(2-1) * (1*h) + 2*1*D) / (2*q m h D) - 1*h
  have hq := q_pos hm hD h
  norm_num
  field_simp
  nlinarith [q_sq hm hD h]

theorem logPeak_identity (hm : 0 < m) (hD : 0 < D) (h : ℝ) :
    m * deriv (fun r => peak r h D) m = logPeak m h D := by
  rw [(hasDerivAt_peak hm hD h).deriv, mul_div_cancel₀ _ hm.ne']

theorem logPeak_bounds (hm : 0 < m) (hh : 0 ≤ h) (hD : 0 < D) :
    0 ≤ logPeak m h D ∧ logPeak m h D ≤ peak m h D := by
  have hq := q_pos hm hD h
  unfold logPeak
  refine ⟨by positivity, (div_le_iff₀ (by positivity)).mpr ?_⟩
  have hg := peak_pos hm hD h
  have : peak m h D ≤ 2*q m h D := by unfold peak; nlinarith
  nlinarith [mul_le_mul_of_nonneg_left this hg.le]

theorem peak_bounds (hm : 0 < m) (hh : 0 ≤ h) (hD : 0 < D) :
    peak m h D ≤ Real.sqrt (2*m*D) ∧ peak m h D * h ≤ D := by
  have hg := peak_pos hm hD h
  have he : peak m h D ^ 2 + 2*m*(peak m h D*h) = 2*m*D := by
    unfold peak
    nlinarith [q_sq hm hD h]
  constructor
  · apply Real.le_sqrt_of_sq_le
    nlinarith [mul_nonneg (show 0 ≤ 2*m by positivity) (mul_nonneg hg.le hh)]
  · apply le_of_mul_le_mul_left _ (show 0 < 2*m by positivity)
    nlinarith [sq_nonneg (peak m h D)]

theorem frozen_continuous (d : ℕ) (A D R : ℝ) : Continuous (frozen d A D R) := by
  unfold frozen peak q
  fun_prop

theorem frozen_bound (hd : 2 ≤ d) (hA : 0 < A) (hD : 0 < D) (hm : 0 < m)
    (hmR : m ≤ R) (s : ℝ) :
    frozen d A D m s ≤ (2 * Real.sqrt (2*R*D) + D/A) * (1+s^2)⁻¹ := by
  have hg : 0 < frozen d A D m s := peak_pos hm hD _
  have hb := peak_bounds hm (show 0 ≤ A*|s|^d by positivity) hD
  have hs : frozen d A D m s ≤ Real.sqrt (2*R*D) :=
    hb.1.trans (Real.sqrt_le_sqrt (by nlinarith))
  rw [← div_eq_mul_inv, le_div_iff₀ (by positivity)]
  rcases le_total |s| 1 with hx | hx
  · have hx' : s^2 ≤ 1 := by nlinarith [sq_abs s, abs_nonneg s]
    nlinarith [div_pos hD hA]
  · have hx' : s^2 ≤ |s|^d := by
      rw [← sq_abs s]
      exact pow_le_pow_right₀ hx hd
    have he : frozen d A D m s * |s|^d ≤ D/A := by
      rw [le_div_iff₀ hA, mul_assoc, mul_comm _ A]
      exact hb.2
    nlinarith [mul_le_mul_of_nonneg_left hx' hg.le, Real.sqrt_nonneg (2*R*D)]

theorem frozen_integrable (hd : 2 ≤ d) (hA : 0 < A) (hD : 0 < D) (hm : 0 < m) :
    Integrable (frozen d A D m) := by
  apply (integrable_inv_one_add_sq.const_mul (2*Real.sqrt (2*m*D)+D/A)).mono'
    (frozen_continuous _ _ _ _).aestronglyMeasurable
  filter_upwards with s
  rw [Real.norm_of_nonneg (show 0 ≤ frozen d A D m s from (peak_pos hm hD _).le)]
  exact frozen_bound hd hA hD hm le_rfl s

theorem coeff_pos (hd : 2 ≤ d) (hA : 0 < A) (hD : 0 < D) :
    0 < coeff d A D := by
  exact integral_pos_of_integrable_nonneg_ne_zero (frozen_continuous _ _ _ _)
    (frozen_integrable hd hA hD one_pos) (fun s => (peak_pos one_pos hD _).le)
    (x := 0) (peak_pos one_pos hD _).ne'


theorem frozen_rescale (hd : 0 < d) (hR : 0 < R) (A D s : ℝ) :
    frozen d A D R s = Real.sqrt R *
      frozen d A D 1 (R ^ (1/(2*(d:ℝ))) * s) := by
  have hd' : 0 < (d:ℝ) := by exact_mod_cast hd
  have hp : (R ^ (1/(2*(d:ℝ))))^d = Real.sqrt R := by
    rw [← Real.rpow_mul_natCast hR.le, Real.sqrt_eq_rpow]
    congr 1
    field_simp
  have hr := Real.sq_sqrt hR.le
  unfold frozen peak q
  rw [abs_mul, abs_of_pos (Real.rpow_pos_of_pos hR _), mul_pow _ _ d, hp, mul_sub,
    ← Real.sqrt_mul hR.le]
  congr 1
  · congr 1
    ring_nf
    simp only [hr]
    ring
  · linear_combination - A * |s|^d * hr

/-- Exact change of scale on the whole line, before truncating the tails. -/
theorem frozen_integral (hd : 0 < d) (hR : 0 < R) (A D : ℝ) :
    (∫ s, frozen d A D R s) = coeff d A D * R ^ beta d := by
  have hd' : 0 < (d:ℝ) := by exact_mod_cast hd
  simp_rw [frozen_rescale hd hR A D]
  rw [integral_const_mul, Measure.integral_comp_mul_left, smul_eq_mul,
      abs_of_pos (inv_pos.mpr (Real.rpow_pos_of_pos hR _)), Real.sqrt_eq_rpow]
  have he : beta d = 1/2 - 1/(2*(d:ℝ)) := by unfold beta; field_simp
  rw [he, Real.rpow_sub hR]
  unfold coeff
  ring

/-- The differentiated integrand has a common integrable majorant near R. -/
theorem frozen_hasDerivAt (hd : 2 ≤ d) (hA : 0 < A) (hD : 0 < D) (hR : 0 < R) :
    Integrable (fun s : ℝ => logPeak R (A*|s|^d) D / R) ∧
    HasDerivAt (fun r => ∫ s, frozen d A D r s)
      (∫ s : ℝ, logPeak R (A*|s|^d) D / R) R := by
  let C := 2 * Real.sqrt (2*(2*R)*D) + D/A
  apply hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := fun r => frozen d A D r) (F' := fun r s => logPeak r (A*|s|^d) D / r)
    (Ioo_mem_nhds (show R/2 < R by linarith) (show R < 2*R by linarith))
    (Eventually.of_forall fun r => (frozen_continuous d A D r).aestronglyMeasurable)
    (frozen_integrable hd hA hD hR) _ _
    ((integrable_inv_one_add_sq.const_mul C).div_const (R/2))
  · filter_upwards with s r hr
    exact hasDerivAt_peak (by linarith [hr.1]) hD _
  · apply Measurable.aestronglyMeasurable
    unfold logPeak peak q
    fun_prop
  · filter_upwards with s r hr
    have hr' : 0 < r := by linarith [hr.1]
    have hb := logPeak_bounds hr' (show 0 ≤ A*|s|^d by positivity) hD
    rw [Real.norm_of_nonneg (div_nonneg hb.1 hr'.le)]
    have ht := hb.2.trans (frozen_bound hd hA hD hr' hr.2.le s)
    exact div_le_div₀ (hb.1.trans ht) ht (by linarith) hr.1.le

/-- The second constant in (peakcost), obtained by differentiating the first. -/
theorem frozen_log_integral (hd : 2 ≤ d) (hA : 0 < A) (hD : 0 < D) (hR : 0 < R) :
    (∫ s : ℝ, logPeak R (A*|s|^d) D) = beta d * coeff d A D * R ^ beta d := by
  have h1 := (frozen_hasDerivAt hd hA hD hR).2
  have h2 : HasDerivAt (fun r : ℝ => ∫ s, frozen d A D r s)
      (coeff d A D * (1 * beta d * R ^ (beta d - 1))) R := by
    apply (((hasDerivAt_id' R).rpow_const (p := beta d) (Or.inl hR.ne')).const_mul
      (coeff d A D)).congr_of_eventuallyEq
    filter_upwards [eventually_gt_nhds hR] with r hr
    exact frozen_integral (by omega) hr A D
  have he := h1.unique h2
  rw [integral_div, Real.rpow_sub hR, Real.rpow_one] at he
  field_simp at he
  linear_combination he

end PrimePeriod.Crossing
end
