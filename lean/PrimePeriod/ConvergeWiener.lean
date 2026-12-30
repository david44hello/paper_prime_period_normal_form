-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Mathlib
public import PrimePeriod.ConvergePhase

@[expose] public section
noncomputable section

namespace PrimePeriod.Converge
open Set Metric Filter Topology
open scoped NNReal


/-! ## Multiplication on the exponential Wiener algebra

The coefficients in B already incorporate exp(ρ |l|). We construct a bounded
bilinear convolution as a pair of absolutely convergent sums in Banach spaces.
The product of two basis vectors has weight at most one. -/

section Extension
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
    {a : ℤ → E}

theorem basis_summable (ha : ∀ i, ‖a i‖ ≤ 1) (x : B) :
    Summable (fun i => x i • a i) := by
  refine Summable.of_norm_bounded (sum_modes x).summable ?_
  intro i
  rw [norm_smul]
  exact mul_le_of_le_one_right (norm_nonneg _) (ha i)

def basisExtension (a : ℤ → E) (ha : ∀ i, ‖a i‖ ≤ 1) : B →L[ℂ] E :=
  LinearMap.mkContinuous
    ({ toFun := fun x => ∑' i, x i • a i
       map_add' := by
         intro x y
         simp only [FunLike.coe_add, Pi.add_apply, add_smul]
         exact (basis_summable ha x).tsum_add (basis_summable ha y)
       map_smul' := by
         intro c x
         simp only [FunLike.coe_smul, Pi.smul_apply, smul_eq_mul, mul_smul, RingHom.id_apply]
         exact (basis_summable ha x).tsum_const_smul c } : B →ₗ[ℂ] E)
    1 (by
      intro x
      rw [one_mul]
      refine (basis_summable ha x).hasSum.norm_le_of_bounded (sum_modes x) ?_
      intro i
      rw [norm_smul]
      exact mul_le_of_le_one_right (norm_nonneg _) (ha i))

lemma basis_sum (ha : ∀ i, ‖a i‖ ≤ 1) (x : B) :
    HasSum (fun i => x i • a i) (basisExtension a ha x) :=
  (basis_summable ha x).hasSum

lemma basis_bound (ha : ∀ i, ‖a i‖ ≤ 1) : ‖basisExtension a ha‖ ≤ 1 := by
  apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
  intro x
  rw [one_mul]
  refine (basis_sum ha x).norm_le_of_bounded (sum_modes x) ?_
  intro i
  rw [norm_smul]
  exact mul_le_of_le_one_right (norm_nonneg _) (ha i)

end Extension

def basisProduct (ρ : ℝ) (l m : ℤ) : B :=
  putMode (l+m) (Complex.exp ((ρ : ℂ) * (|(l : ℝ) + (m : ℝ)| - |(l : ℝ)| - |(m : ℝ)|)))

variable {ρ : ℝ}

lemma basisProduct_bound (hρ : 0 < ρ) (l m : ℤ) : ‖basisProduct ρ l m‖ ≤ 1 := by
  unfold basisProduct putMode
  rw [lp.singleContinuousLinearMap_apply, lp.norm_single (by norm_num), Complex.norm_exp,
    Real.exp_le_one_iff]
  simp only [Complex.mul_re, Complex.sub_re, Complex.sub_im, Complex.ofReal_re,
    Complex.ofReal_im, zero_mul, sub_zero]
  exact mul_nonpos_of_nonneg_of_nonpos hρ.le (by linarith [abs_add_le (l:ℝ) (m:ℝ)])

def shift (hρ : 0 < ρ) (l : ℤ) : B →L[ℂ] B :=
  basisExtension (basisProduct ρ l) (basisProduct_bound hρ l)

def product (hρ : 0 < ρ) : B →L[ℂ] B →L[ℂ] B :=
  basisExtension (shift hρ) (fun l => basis_bound (basisProduct_bound hρ l))

theorem product_norm (hρ : 0 < ρ) : ‖product hρ‖ ≤ 1 :=
  basis_bound (a := shift hρ) (fun l => basis_bound (basisProduct_bound hρ l))

theorem product_bound (hρ : 0 < ρ) (x z : B) :
    ‖product hρ x z‖ ≤ ‖x‖ * ‖z‖ := by
  exact ((product hρ x).le_opNorm z).trans (mul_le_mul_of_nonneg_right
    (((product hρ).le_opNorm x).trans (mul_le_of_le_one_left (norm_nonneg _) (product_norm hρ)))
    (norm_nonneg _))

lemma eval_single (hρ : 0 < ρ) (y : ℝ) (l : ℤ) (c : ℂ) :
    evaluator ρ y (putMode l c) = c * wave ρ l y := by
  refine (phase_hasSum hρ (putMode l c) y).unique ?_
  have he : putMode l c l = c := lp.single_apply_self (E := fun _ : ℤ => ℂ) 1 l c
  rw [← show putMode l c l * wave ρ l y = c * wave ρ l y by rw [he]]
  apply hasSum_single l
  intro i hi
  rw [show putMode l c i = 0 from lp.single_apply_ne (E := fun _ : ℤ => ℂ) 1 l c hi, zero_mul]

@[simp] lemma eval_unit (hρ : 0 < ρ) (y : ℝ) : evaluator ρ y unitMode = 1 := by
  change evaluator ρ y (putMode 0 1) = 1
  simpa [wave] using eval_single hρ y 0 1

lemma eval_basisProduct (hρ : 0 < ρ) (y : ℝ) (l m : ℤ) :
    evaluator ρ y (basisProduct ρ l m) = wave ρ l y * wave ρ m y := by
  rw [basisProduct, eval_single hρ]
  simp only [wave, Int.cast_add, ← Complex.exp_add]
  congr 1
  ring

lemma eval_shift (hρ : 0 < ρ) (y : ℝ) (l : ℤ) (x : B) :
    evaluator ρ y (shift hρ l x) = wave ρ l y * evaluator ρ y x := by
  have h := (evaluator ρ y).hasSum (basis_sum (basisProduct_bound hρ l) x)
  refine h.unique (((phase_hasSum hρ x y).mul_left (wave ρ l y)).congr_fun ?_)
  intro m
  rw [map_smul, eval_basisProduct hρ, smul_eq_mul]
  ring

theorem eval_product (hρ : 0 < ρ) (y : ℝ) (x z : B) :
    evaluator ρ y (product hρ x z) = evaluator ρ y x * evaluator ρ y z := by
  have hs := (ContinuousLinearMap.apply ℂ B z).hasSum
    (basis_sum (a := shift hρ) (fun l => basis_bound (basisProduct_bound hρ l)) x)
  refine ((evaluator ρ y).hasSum hs).unique
    (((phase_hasSum hρ x y).mul_right (evaluator ρ y z)).congr_fun ?_)
  intro l
  change evaluator ρ y (x l • shift hρ l z) = _
  rw [map_smul, eval_shift hρ, smul_eq_mul]
  ring

theorem eval_bound (hρ : 0 < ρ) (y : ℝ) (x : B) : ‖evaluator ρ y x‖ ≤ ‖x‖ := by
  refine (phase_hasSum hρ x y).norm_le_of_bounded (sum_modes x) ?_
  intro l
  rw [norm_mul, wave, Complex.norm_exp]
  refine mul_le_of_le_one_right (norm_nonneg _) (Real.exp_le_one_iff.mpr ?_)
  simp
  positivity

abbrev period : ℝ := 2 * Real.pi
abbrev Circle := AddCircle period
scoped instance periodPositive : Fact (0 < period) := ⟨by unfold period; positivity⟩

lemma fourier_wave (n : ℤ) (y : ℝ) :
    AddCircle.fourier n (y : Circle) = Complex.exp ((n:ℂ) * y * Complex.I) := by
  rw [AddCircle.fourier_coe_apply]
  have hp : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  unfold period
  push_cast
  congr 1
  field_simp

def unweight (ρ : ℝ) (v : B) (i : ℤ) := v i * Complex.exp (-(ρ:ℂ) * |(i:ℝ)|)

lemma circle_sum (hρ : 0 < ρ) (v : B) (y : ℝ) :
    HasSum (fun i => AddCircle.fourier i (y : Circle) • unweight ρ v i)
      (evaluator ρ y v) := by
  refine (phase_hasSum hρ v y).congr_fun ?_
  intro i
  rw [fourier_wave, smul_eq_mul, unweight, wave, Complex.exp_add]
  ring

theorem extract_coeff (hρ : 0 < ρ) (v : B) (n : ℤ) :
    unweight ρ v n = (1 / period) • ∫ y in (0:ℝ)..period,
      AddCircle.fourier (-n) (y : Circle) * evaluator ρ y v := by
  have hs : Summable (fun i => ‖unweight ρ v i‖) := by
    simpa [norm_smul] using (circle_sum hρ v 0).summable.norm
  have he := congrFun (AddCircle.fourierCoeff_tsum_fourier_smul (T := period) hs) n
  rw [AddCircle.fourierCoeff_eq_intervalIntegral _ _ 0, zero_add] at he
  rw [← he]
  simp_rw [fun y : ℝ => (circle_sum hρ v y).tsum_eq, smul_eq_mul]

theorem eval_ext (hρ : 0 < ρ) {v w : B} (h : ∀ y : ℝ, evaluator ρ y v = evaluator ρ y w) :
    v = w := by
  apply lp.ext
  funext n
  have he : unweight ρ v n = unweight ρ w n := by
    rw [extract_coeff hρ, extract_coeff hρ]
    simp_rw [h]
  exact mul_right_cancel₀ (Complex.exp_ne_zero _) he

@[simp] theorem product_unit (hρ : 0 < ρ) (v : B) : product hρ v unitMode = v := by
  refine eval_ext hρ fun y => ?_
  rw [eval_product hρ, eval_unit hρ, mul_one]

end PrimePeriod.Converge
