-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Mathlib
public import PrimePeriod.CrossingLower

@[expose] public section

noncomputable section
open Filter Set MeasureTheory
open scoped Topology NNReal
namespace PrimePeriod.Crossing

/-! Quantitative integration of the peak error and the discarded tails. -/

variable {a δ A D R K : ℝ} {d : ℕ}

theorem log_kernel (ha : 0 < a) (hδ : 0 < δ) :
    (∫ s : ℝ in -a..a, (δ+|s|)⁻¹) = 2*Real.log ((δ+a)/δ) := by
  let f := fun s : ℝ => (δ+|s|)⁻¹
  have hc : Continuous f := (continuous_const.add continuous_id.abs).inv₀
    (fun x => ne_of_gt (add_pos_of_pos_of_nonneg hδ (abs_nonneg x)))
  have hh : (∫ s in (0:ℝ)..a, f s) = Real.log ((δ+a)/δ) := by
    calc
      _ = ∫ s in (0:ℝ)..a, (δ+s)⁻¹ := by
        apply intervalIntegral.integral_congr
        intro s hs
        rw [uIcc_of_le ha.le] at hs
        simp [f, abs_of_nonneg hs.1]
      _ = _ := by
        rw [intervalIntegral.integral_comp_add_left (fun x : ℝ => x⁻¹) δ, add_zero,
          integral_inv_of_pos hδ (by positivity)]
  have hneg := intervalIntegral.integral_comp_neg (a := 0) (b := a) f
  simp only [f, abs_neg, neg_zero] at hneg
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (hc.intervalIntegrable (-a) 0) (hc.intervalIntegrable 0 a)]
  change (∫ s in -a..(0:ℝ), f s) + (∫ s in (0:ℝ)..a, f s) = _
  unfold f at *
  rw [← hneg, hh, two_mul]

theorem log_kernel_bound (ha : 0 < a) (ha' : a ≤ 1) (hδ : 0 < δ) (hR : 1 ≤ R)
    (hs : δ⁻¹ ≤ R) (hK : 0 ≤ K) {f : ℝ → ℝ}
    (hf : ∀ s ∈ Ioc (-a) a, |f s| ≤ K * (δ+|s|)⁻¹) :
    |∫ s in -a..a, f s| ≤ K * (2*Real.log (2*R)) := by
  have hc : Continuous (fun s : ℝ => K * (δ+|s|)⁻¹) :=
    continuous_const.mul ((continuous_const.add continuous_id.abs).inv₀
      (fun x => ne_of_gt (add_pos_of_pos_of_nonneg hδ (abs_nonneg x))))
  have hle := intervalIntegral.norm_integral_le_of_norm_le (f := f)
    (show -a ≤ a by linarith) (ae_of_all _ fun s h => by rw [Real.norm_eq_abs]; exact hf s h)
    (hc.intervalIntegrable (-a) a (μ := volume))
  rw [Real.norm_eq_abs, intervalIntegral.integral_const_mul, log_kernel ha hδ] at hle
  apply hle.trans
  apply mul_le_mul_of_nonneg_left _ hK
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  apply Real.log_le_log (by positivity)
  rw [add_div, div_self hδ.ne', div_eq_mul_inv]
  nlinarith [inv_pos.mpr hδ]

def envelope (A D : ℝ) := 2 * Real.sqrt (2*D) + D/A

theorem weighted_frozen (hd : 2 ≤ d) (hA : 0 < A) (hD : 0 < D) (hR : 0 < R) (s : ℝ) :
    |s| * frozen d A D R s ≤ 2*envelope A D * R ^ loss d *
      ((R ^ (1/(2*(d:ℝ))))⁻¹ + |s|)⁻¹ := by
  let u := R ^ (1/(2*(d:ℝ)))
  have hu : 0 < u := by unfold u; positivity
  have hd' : 0 < (d:ℝ) := by exact_mod_cast (show 0 < d by omega)
  have hl : R ^ loss d = Real.sqrt R / u^2 := by
    have he : loss d = 1/2 - (1/(2*(d:ℝ))) * (2:ℕ) := by
      unfold loss beta
      push_cast
      field_simp
      ring
    rw [he, Real.rpow_sub hR, Real.rpow_mul_natCast hR.le, Real.sqrt_eq_rpow]
  have hb : frozen d A D 1 (u*s) ≤ envelope A D * (1+(u*s)^2)⁻¹ := by
    simpa [envelope] using frozen_bound hd hA hD one_pos le_rfl (u*s)
  rw [frozen_rescale (by omega) hR, hl]
  change |s| * (Real.sqrt R * frozen d A D 1 (u*s)) ≤
    2*envelope A D * (Real.sqrt R / u^2) * (u⁻¹+|s|)⁻¹
  apply (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hb (Real.sqrt_nonneg R))
    (abs_nonneg s)).trans
  have hc : 0 < envelope A D := by unfold envelope; positivity
  have hw : 0 < u⁻¹+|s| := by positivity
  have hx : 0 < 1+(u*s)^2 := by positivity
  rw [← div_eq_mul_inv _ (u⁻¹+|s|), le_div_iff₀ hw]
  field_simp
  nlinarith [sq_nonneg (u*|s|-1), sq_abs s,
    show (u*|s|)^2 = (u*s)^2 by rw [mul_pow, sq_abs, mul_pow]]

/-- Uniform in R, including the discarded portions on both sides. -/
theorem frozen_tail_bound (hd : 2 ≤ d) (ha : 0 < a) (ha' : a ≤ 1)
    (hA : 0 < A) (hD : 0 < D) (hR : 0 < R) {s : ℝ} (hs : a ≤ |s|) :
    frozen d A D R s ≤ (2 * D / (A * a^d)) * (1 + s^2)⁻¹ := by
  have hg : 0 < frozen d A D R s := peak_pos hR hD _
  have hb : frozen d A D R s * (A*|s|^d) ≤ D :=
    (peak_bounds hR (show 0 ≤ A*|s|^d by positivity) hD).2
  have he : (1+s^2)*a^d ≤ 2*|s|^d := by
    have hx := pow_le_pow_left₀ ha.le hs d
    rcases le_total |s| 1 with h | h
    · have : s^2 ≤ 1 := by nlinarith [sq_abs s, abs_nonneg s]
      nlinarith [pow_nonneg ha.le d]
    · have ha1 := pow_le_one₀ ha.le ha' (n := d)
      have hsq : s^2 ≤ |s|^d := by rw [← sq_abs]; exact pow_le_pow_right₀ h hd
      nlinarith [mul_le_mul_of_nonneg_left ha1 (sq_nonneg s)]
  rw [← div_eq_mul_inv, le_div_iff₀ (by positivity), le_div_iff₀ (by positivity)]
  nlinarith [mul_le_mul_of_nonneg_left he (mul_nonneg hg.le hA.le)]

def tail (a A D : ℝ) (d : ℕ) :=
  ∫ s : ℝ, (2 * D / (A*a^d)) * (1+s^2)⁻¹

/-- A single perturbation bound works for both the peak and its log derivative. -/
theorem peak_error (hd : 2 ≤ d) (ha : 0 < a) (ha' : a ≤ 1) (hA : 0 < A)
    (hD : 0 < D) (hR : 1 ≤ R) (hK : 0 ≤ K) {f g : ℝ → ℝ}
    (hi : IntervalIntegrable f volume (-a) a) (hg : Integrable g)
    (hb : ∀ s, |g s| ≤ frozen d A D R s)
    (he : ∀ s ∈ Ioc (-a) a, |f s - g s| ≤ K * (|s| * frozen d A D R s)) :
    |(∫ s in -a..a, f s) - ∫ s, g s| ≤
      K * (2 * envelope A D * R ^ loss d) * (2*Real.log (2*R)) + tail a A D d := by
  have hR' : 0 < R := by linarith
  have hd' : 2 ≤ (d:ℝ) := by exact_mod_cast hd
  have hs : ((R ^ (1/(2*(d:ℝ))))⁻¹)⁻¹ ≤ R := by
    rw [inv_inv]
    exact Real.rpow_le_self_of_one_le hR ((div_le_iff₀ (by linarith)).mpr (by linarith))
  have henv : 0 < envelope A D := by unfold envelope; positivity
  have h1 : |(∫ s in -a..a, f s) - ∫ s in -a..a, g s| ≤
      K * (2 * envelope A D * R ^ loss d) * (2*Real.log (2*R)) := by
    rw [← intervalIntegral.integral_sub hi hg.intervalIntegrable]
    apply log_kernel_bound ha ha' (by positivity) hR hs (by positivity)
    intro s h
    rw [mul_assoc K]
    exact (he s h).trans (mul_le_mul_of_nonneg_left (weighted_frozen hd hA hD hR' s) hK)
  have h2 : |(∫ s in -a..a, g s) - ∫ s, g s| ≤ tail a A D d := by
    rw [intervalIntegral.integral_of_le (by linarith), ← integral_add_compl measurableSet_Ioc hg,
      ← sub_sub, sub_self, zero_sub, abs_neg, ← Real.norm_eq_abs]
    have hmaj := integrable_inv_one_add_sq.const_mul (2*D/(A*a^d))
    refine (norm_integral_le_of_norm_le hmaj.integrableOn ?_).trans
      (setIntegral_le_integral hmaj (ae_of_all _ (fun s => by positivity)))
    filter_upwards [ae_restrict_mem measurableSet_Ioc.compl] with s h
    rw [Real.norm_eq_abs]
    apply (hb s).trans (frozen_tail_bound hd ha ha' hA hD hR' _)
    by_contra! hx
    exact h ⟨(abs_lt.mp hx).1, (abs_lt.mp hx).2.le⟩
  exact (abs_sub_le _ _ _).trans (add_le_add h1 h2)

end PrimePeriod.Crossing
end
