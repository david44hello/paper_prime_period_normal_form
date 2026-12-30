-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Mathlib

@[expose] public section
noncomputable section

namespace PrimePeriod.Converge
open Set Metric Filter Topology
open scoped NNReal

/-! The coordinate at l is exp(ρ|l|) times the usual Fourier coefficient.
The weight commutes with every diagonal operator below. M denotes multiplication
by 1/k in these coordinates. No phase translation on the complex strip is used. -/

abbrev B := lp (fun _ : ℤ => ℂ) 1

def unitMode : B := lp.single 1 0 1

@[simp] lemma unitMode_zero : unitMode 0 = 1 := lp.single_apply_self ..

lemma unitMode_ne {l : ℤ} (hl : l ≠ 0) : unitMode l = 0 :=
  lp.single_apply_ne _ _ _ hl

@[simp] lemma norm_unitMode : ‖unitMode‖ = 1 := by
  rw [unitMode, lp.norm_single (by norm_num), norm_one]

def delta (t : ℂ) := min 1 |t.im|

lemma delta_pos {t : ℂ} (h : t.im ≠ 0) : 0 < delta t :=
  lt_min one_pos (abs_pos.mpr h)

lemma delta_le (t : ℂ) : delta t ≤ 1 := min_le_left _ _

def forward (t : ℂ) (l : ℤ) := Complex.exp (l * t * Complex.I) - 1
def backward (t : ℂ) (l : ℤ) := 1 - Complex.exp ((-l : ℤ) * t * Complex.I)

lemma exp_separation (z : ℂ) :
    1 - Real.exp (-|z.re|) ≤ ‖Complex.exp z - 1‖ := by
  have h := norm_sub_norm_le (Complex.exp z) 1
  have k := norm_sub_norm_le (1 : ℂ) (Complex.exp z)
  rw [norm_one, Complex.norm_exp] at h
  rw [norm_one, Complex.norm_exp, norm_sub_rev] at k
  rcases le_total 0 z.re with hp|hn
  · rw [abs_of_nonneg hp]
    have a := Real.add_one_le_exp z.re
    have b := Real.add_one_le_exp (-z.re)
    linarith
  · simpa [abs_of_nonpos hn] using k

lemma forward_separation (t : ℂ) {l : ℤ} (hl : l ≠ 0) :
    1 - Real.exp (-|t.im|) ≤ ‖forward t l‖ := by
  refine le_trans ?_ (exp_separation _)
  refine sub_le_sub_left (Real.exp_le_exp.mpr (neg_le_neg ?_)) _
  simp only [Complex.mul_re, Complex.mul_im, Complex.intCast_re, Complex.intCast_im,
    Complex.I_re, Complex.I_im, mul_zero, zero_mul, add_zero, mul_one, zero_sub, abs_neg,
    abs_mul]
  have hl' : (1 : ℝ) ≤ |(l : ℝ)| := by
    exact_mod_cast (show 1 ≤ |l| by rw [abs_eq_max_neg]; omega)
  exact le_mul_of_one_le_left (abs_nonneg _) hl'

lemma delta_separation (t : ℂ) :
    delta t / 2 ≤ 1 - Real.exp (-|t.im|) := by
  have h : delta t ≤ |t.im| := min_le_right _ _
  have hp := Real.exp_pos |t.im|
  rw [Real.exp_neg, le_sub_comm, inv_le_iff_one_le_mul₀ hp]
  have hd := delta_le t
  have hn : 0 ≤ delta t := le_min zero_le_one (abs_nonneg _)
  have he := Real.add_one_le_exp |t.im|
  nlinarith [mul_nonneg (show 0 ≤ 1 - delta t / 2 by linarith)
    (show 0 ≤ Real.exp |t.im| - (delta t + 1) by linarith)]

def Separated (d : ℤ → ℂ) (η : ℝ) : Prop := ∀ l, l ≠ 0 → η ≤ ‖d l‖

lemma forward_bound (t : ℂ) : Separated (forward t) (delta t / 2) :=
  fun _ hl => (delta_separation t).trans (forward_separation t hl)

lemma backward_bound (t : ℂ) : Separated (backward t) (delta t / 2) := by
  intro l hl
  rw [backward, norm_sub_rev]
  exact forward_bound t (-l) (neg_ne_zero.mpr hl)

section Div

variable {d : ℤ → ℂ} {η : ℝ}

def quotient (d : ℤ → ℂ) (x : B) (l : ℤ) : ℂ := if l = 0 then 0 else x l / d l

lemma quotient_le (h : Separated d η) (hp : 0 < η) (x : B) (l : ℤ) :
    ‖quotient d x l‖ ≤ ‖(((η⁻¹ : ℝ) : ℂ) • x : B) l‖ := by
  change _ ≤ ‖((η⁻¹ : ℝ) : ℂ) * x l‖
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hp)]
  unfold quotient
  split_ifs with hl
  · rw [norm_zero]; positivity
  rw [norm_div, mul_comm, ← div_eq_mul_inv]
  exact div_le_div_of_nonneg_left (norm_nonneg _) hp (h l hl)

def divide (h : Separated d η) (hp : 0 < η) : B →L[ℂ] B :=
  LinearMap.mkContinuous
    ({ toFun := fun x => ⟨quotient d x, (lp.memℓp (((η⁻¹ : ℝ) : ℂ) • x : B)).mono'
         (quotient_le h hp x)⟩
       map_add' := by
         intro x y
         apply lp.ext
         funext l
         change quotient d (x+y) l = quotient d x l + quotient d y l
         simp [quotient, add_div]
         split <;> simp_all
       map_smul' := by
         intro c x
         apply lp.ext
         funext l
         change quotient d (c • x) l = c * quotient d x l
         simp [quotient, mul_div_assoc, mul_ite] } : B →ₗ[ℂ] B)
    η⁻¹ (by
      intro x
      refine (lp.norm_mono (by norm_num) (y := (((η⁻¹ : ℝ) : ℂ) • x : B))
        (quotient_le h hp x)).trans ?_
      rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hp)])

lemma divide_bound (h : Separated d η) (hp : 0 < η) (x : B) :
    ‖divide h hp x‖ ≤ η⁻¹ * ‖x‖ := by
  refine (lp.norm_mono (by norm_num) (x := divide h hp x)
    (y := (((η⁻¹ : ℝ) : ℂ) • x : B)) (quotient_le h hp x)).trans ?_
  rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hp)]

@[simp] lemma divide_zero_mode (h : Separated d η) (hp : 0 < η) (x : B) :
    divide h hp x 0 = 0 := by
  change quotient d x 0 = 0
  simp [quotient]

lemma divide_spec (h : Separated d η) (hp : 0 < η) (x : B) (l : ℤ) :
    d l * divide h hp x l = x l - x 0 * unitMode l := by
  by_cases hl : l = 0
  · simp [hl]
  change d l * quotient d x l = _
  rw [quotient, ite_eq_right hl, unitMode_ne hl, mul_zero, sub_zero,
    mul_div_cancel₀ _ (norm_pos_iff.mp (hp.trans_le (h l hl)))]

end Div

/-- The full zero-mode compatibility condition in the first equation is essential. -/
def Projected (t : ℂ) (M : B →L[ℂ] B) (x w : B × B) : Prop :=
  w.1 0 = 0 ∧
  (∀ l, forward t l * w.1 l = (M w.2 + x.1) l) ∧
  (∀ l, backward t l * w.2 l = x.2 l - x.2 0 * unitMode l)

def Nonresonant (t : ℂ) : Prop :=
  ∀ l, l ≠ 0 → forward t l ≠ 0 ∧ backward t l ≠ 0

lemma nonreal_nonresonant {t : ℂ} (ht : t.im ≠ 0) : Nonresonant t := by
  have hp := half_pos (delta_pos ht)
  exact fun l hl => ⟨norm_pos_iff.mp (hp.trans_le (forward_bound t l hl)),
    norm_pos_iff.mp (hp.trans_le (backward_bound t l hl))⟩

variable {t : ℂ} {M : B →L[ℂ] B} {x w v : B × B}

lemma Projected.compatible (hw : Projected t M x w) : (M w.2 + x.1) 0 = 0 := by
  rw [← hw.2.1 0]; simp [forward]

/-- Uniqueness also at nonresonant real steps, without a bounded inverse. -/
theorem Projected.unique (hw : Projected t M x w) (hv : Projected t M x v)
    (ht : Nonresonant t) (hm : M unitMode 0 ≠ 0) : w = v := by
  have h : w.2 - v.2 = (w.2 0 - v.2 0) • unitMode := by
    apply lp.ext
    funext l
    change w.2 l - v.2 l = (w.2 0 - v.2 0) * unitMode l
    by_cases hl : l = 0
    · simp [hl]
    rw [unitMode_ne hl, mul_zero, sub_eq_zero]
    exact mul_left_cancel₀ (ht l hl).2 ((hw.2.2 l).trans (hv.2.2 l).symm)
  have hc := congrArg (fun p : B => M p 0) h
  change M (w.2 - v.2) 0 = M ((w.2 0 - v.2 0) • unitMode) 0 at hc
  rw [map_sub, map_smul] at hc
  change M w.2 0 - M v.2 0 = (w.2 0 - v.2 0) * M unitMode 0 at hc
  have h₁ : M w.2 0 + x.1 0 = 0 := hw.compatible
  have h₂ : M v.2 0 + x.1 0 = 0 := hv.compatible
  have h₀ : w.2 0 - v.2 0 = 0 := by
    apply (mul_eq_zero.mp (show (w.2 0 - v.2 0) * M unitMode 0 = 0 by
      rw [← hc]; linear_combination h₁ - h₂)).resolve_right hm
  rw [h₀, zero_smul, sub_eq_zero] at h
  refine Prod.ext (lp.ext (funext fun l => ?_)) h
  by_cases hl : l = 0
  · rw [hl, hw.1, hv.1]
  apply mul_left_cancel₀ (ht l hl).1
  rw [hw.2.1, hv.2.1, h]

def avg : B →L[ℂ] ℂ := lp.evalCLM ℂ (fun _ : ℤ => ℂ) 1 0

def momentum (ht : t.im ≠ 0) (M : B →L[ℂ] B) : B × B →L[ℂ] B :=
  let p := (divide (backward_bound t) (half_pos (delta_pos ht))).comp
    (ContinuousLinearMap.snd ℂ B B)
  p - (avg.comp (M.comp p + ContinuousLinearMap.fst ℂ B B)).smulRight
    ((M unitMode 0)⁻¹ • unitMode)

def inverse (ht : t.im ≠ 0) (M : B →L[ℂ] B) : B × B →L[ℂ] B × B :=
  let p := momentum ht M
  ((divide (forward_bound t) (half_pos (delta_pos ht))).comp
    (M.comp p + ContinuousLinearMap.fst ℂ B B)).prod p

lemma momentum_eq (ht : t.im ≠ 0) (M : B →L[ℂ] B) (x : B × B) :
    momentum ht M x =
      let p := divide (backward_bound t) (half_pos (delta_pos ht)) x.2
      p - ((M p + x.1) 0 / M unitMode 0) • unitMode := by
  dsimp only
  rw [div_eq_mul_inv _ (M unitMode 0), mul_smul]
  rfl

/-- Formula (convinverse) solves both projected equations, mode by mode. -/
theorem inverse_spec (ht : t.im ≠ 0) (hm : M unitMode 0 ≠ 0) (x : B × B) :
    Projected t M x (inverse ht M x) := by
  let p := divide (backward_bound t) (half_pos (delta_pos ht)) x.2
  let c := (M p + x.1) 0 / M unitMode 0
  have he : momentum ht M x = p - c • unitMode := momentum_eq ht M x
  have hc : (M (momentum ht M x) + x.1) 0 = 0 := by
    rw [he, map_sub, map_smul]
    change M p 0 - c * M unitMode 0 + x.1 0 = 0
    rw [show c * M unitMode 0 = M p 0 + x.1 0 from div_mul_cancel₀ _ hm]
    ring
  refine ⟨divide_zero_mode (forward_bound t) (half_pos (delta_pos ht)) _, ?_, ?_⟩
  · intro l
    exact (divide_spec (forward_bound t) (half_pos (delta_pos ht))
      (M (momentum ht M x) + x.1) l).trans (by rw [hc, zero_mul, sub_zero]; rfl)
  · intro l
    change backward t l * momentum ht M x l = _
    rw [he]
    change backward t l * (p l - c * unitMode l) = _
    by_cases hl : l = 0
    · simp [hl, backward]
    rw [unitMode_ne hl, mul_zero, sub_zero, mul_zero, sub_zero]
    simpa only [unitMode_ne hl, mul_zero, sub_zero] using
      divide_spec (backward_bound t) (half_pos (delta_pos ht)) x.2 l


def momentumConstant (m μ : ℝ) := 1 + (m + 1) * μ
def inverseConstant (m μ : ℝ) :=
  4 * (momentumConstant m μ + (m * momentumConstant m μ + 1))

lemma momentum_bound {m μ : ℝ} (ht : t.im ≠ 0)
    (hm : ‖M‖ ≤ m) (hμ : ‖M unitMode 0‖⁻¹ ≤ μ) (x : B × B) :
    ‖momentum ht M x‖ ≤ momentumConstant m μ * ((delta t / 2)⁻¹ * ‖x‖) := by
  let L := (delta t / 2)⁻¹
  let p := divide (backward_bound t) (half_pos (delta_pos ht)) x.2
  have hL : 1 ≤ L := one_le_inv₀ (half_pos (delta_pos ht)) |>.mpr (by linarith [delta_le t])
  have hL' := zero_le_one.trans hL
  have hp : ‖p‖ ≤ L * ‖x‖ :=
    (divide_bound _ _ _).trans (mul_le_mul_of_nonneg_left (norm_snd_le x) hL')
  have hq : ‖(M p + x.1) 0‖ ≤ (m + 1) * (L * ‖x‖) := by
    refine (lp.norm_apply_le_norm (by norm_num) _ _).trans ((norm_add_le _ _).trans ?_)
    rw [add_mul, one_mul]
    exact add_le_add ((M.le_opNorm p).trans (mul_le_mul hm hp (norm_nonneg _)
      ((norm_nonneg _).trans hm))) ((norm_fst_le x).trans
        (le_mul_of_one_le_left (norm_nonneg _) hL))
  rw [momentum_eq]
  refine (norm_sub_le _ _).trans ?_
  rw [norm_smul, norm_unitMode, mul_one, norm_div, div_eq_mul_inv ‖(M p + x.1) 0‖]
  calc
    _ ≤ L * ‖x‖ + ((m + 1) * (L * ‖x‖)) * μ :=
      add_le_add hp (mul_le_mul hq hμ (by positivity) ((norm_nonneg _).trans hq))
    _ = _ := by unfold L momentumConstant; ring

/-- Uniform constant for the two divisions. Here m bounds the multiplication
operator and μ bounds the reciprocal of the mean. -/
theorem inverse_bound {m μ : ℝ} (ht : t.im ≠ 0)
    (hm : ‖M‖ ≤ m) (hμ : ‖M unitMode 0‖⁻¹ ≤ μ) :
    ‖inverse ht M‖ ≤ inverseConstant m μ / delta t ^ 2 := by
  let L := (delta t / 2)⁻¹
  let P := momentumConstant m μ
  have hm' := (norm_nonneg _).trans hm
  have hμ' := (inv_nonneg.mpr (norm_nonneg _)).trans hμ
  have hP : 0 ≤ P := by unfold P momentumConstant; positivity
  have hL : 1 ≤ L := (one_le_inv₀ (half_pos (delta_pos ht))).mpr (by linarith [delta_le t])
  have hL' := zero_le_one.trans hL
  have hd := delta_pos ht
  rw [show inverseConstant m μ / delta t ^ 2 = (P + (m * P + 1)) * L ^ 2 by
    unfold inverseConstant P L; field_simp; ring]
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro x
  have hp : ‖momentum ht M x‖ ≤ P * (L * ‖x‖) := momentum_bound ht hm hμ x
  rw [Prod.norm_def]
  refine max_le ?_ ?_
  · refine (divide_bound (forward_bound t) (half_pos hd) (M (momentum ht M x) + x.1)).trans ?_
    calc
      _ ≤ L * (m * (P * (L * ‖x‖)) + L * ‖x‖) := by
        refine mul_le_mul_of_nonneg_left ((norm_add_le _ _).trans ?_) hL'
        exact add_le_add ((M.le_opNorm _).trans (mul_le_mul hm hp (norm_nonneg _) hm'))
          ((norm_fst_le _).trans (le_mul_of_one_le_left (norm_nonneg _) hL))
      _ = (m * P + 1) * L ^ 2 * ‖x‖ := by ring
      _ ≤ _ := by gcongr ?_ * _ * _; exact le_add_of_nonneg_left hP
  · refine hp.trans ?_
    rw [← mul_assoc]
    gcongr
    · exact le_add_of_nonneg_right (by positivity)
    · nlinarith


end PrimePeriod.Converge
