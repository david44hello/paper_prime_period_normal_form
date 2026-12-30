-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Mathlib
public import PrimePeriod.ConvergeWiener

@[expose] public section
noncomputable section

namespace PrimePeriod.Converge
open Set Metric Filter Topology
open scoped NNReal


/-! Factorial derivative bounds give weighted Fourier summability with a
uniform constant. The proof sums the integration-by-parts estimates over
all derivative orders with exponential-series weights. -/

variable {f : ℝ → ℝ} {C L ρ : ℝ}

def spectral (f : ℝ → ℝ) (n : ℤ) : ℂ :=
  AddCircle.fourierCoeffOn periodPositive.out (fun y => (f y : ℂ)) n

lemma spectral_integral (f : ℝ → ℝ) (n : ℤ) :
    spectral f n = (1/period) • ∫ y in (0:ℝ)..period,
      AddCircle.fourier (-n) (y : Circle) * (f y : ℂ) := by
  simp only [spectral, AddCircle.fourierCoeffOn_eq_integral, sub_zero, smul_eq_mul]
  rw [sub_zero period]

lemma spectral_bound (h : ∀ y ∈ Icc 0 period, ‖f y‖ ≤ C) (n : ℤ) :
    ‖spectral f n‖ ≤ C := by
  have hp := periodPositive.out
  rw [spectral_integral, norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity)]
  have hb (y : ℝ) (hy : y ∈ Set.uIoc 0 period) :
      ‖AddCircle.fourier (-n) (y : Circle) * (f y : ℂ)‖ ≤ C := by
    rw [Set.uIoc_of_le hp.le] at hy
    rw [fourier_wave, norm_mul, Complex.norm_exp]
    simpa using h y (Ioc_subset_Icc_self hy)
  refine (mul_le_mul_of_nonneg_left (intervalIntegral.norm_integral_le_of_norm_le_const hb)
    (by positivity : 0 ≤ 1 / period)).trans ?_
  rw [sub_zero, abs_of_pos hp]
  exact le_of_eq (by field_simp)

lemma spectral_step (hf : ContDiff ℝ ⊤ f) (hp : Function.Periodic f period)
    {n : ℤ} (hn : n ≠ 0) :
    ‖spectral (deriv f) n‖ = |(n:ℝ)| * ‖spectral f n‖ := by
  have hd (x : ℝ) (_ : x ∈ Set.uIcc 0 period) :
      HasDerivAt (fun y => (f y : ℂ)) ((deriv f x : ℝ) : ℂ) x :=
    ((hf.differentiable (by simp) x).hasDerivAt).ofReal_comp
  have hi : IntervalIntegrable (fun x => ((deriv f x : ℝ) : ℂ)) MeasureTheory.volume 0 period :=
    (Complex.continuous_ofReal.comp
    (hf.continuous_deriv (by simp))).intervalIntegrable 0 period
  have he := AddCircle.fourierCoeffOn_of_hasDerivAt periodPositive.out
    (f' := fun y => ((deriv f y : ℝ) : ℂ)) hn hd hi
  have hper : f period = f 0 := by simpa using hp 0
  change spectral f n = _ at he
  have he' : spectral (deriv f) n = Complex.I * n * spectral f n := by
    rw [he, hper, sub_self, mul_zero, zero_sub, Complex.ofReal_zero, sub_zero]
    change spectral (deriv f) n = Complex.I * n * (1 / (-2 * Real.pi * Complex.I * n) *
      -((period : ℂ) * spectral (deriv f) n))
    have hp' : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
    have hn' : (n:ℂ) ≠ 0 := Int.cast_ne_zero.mpr hn
    unfold period
    push_cast
    field_simp
  rw [he', norm_mul, norm_mul, Complex.norm_I, one_mul]
  simp

lemma spectral_iterate (hf : ContDiff ℝ ⊤ f) (hp : Function.Periodic f period)
    {n : ℤ} (hn : n ≠ 0) (j : ℕ) :
    ‖spectral (iteratedDeriv j f) n‖ = |(n:ℝ)|^j * ‖spectral f n‖ := by
  have hd (k : ℕ) : ContDiff ℝ ⊤ (iteratedDeriv k f) := by
    induction k with
    | zero => simpa using hf
    | succ k ih =>
      rw [iteratedDeriv_succ]
      apply ContDiff.deriv'
      simpa using ih
  induction j with
  | zero => simp
  | succ j ih =>
    have hp' : Function.Periodic (iteratedDeriv j f) period := by
      intro y
      have h := congrFun (iteratedDeriv_comp_add_const j f period) y
      rw [show (fun x => f (x + period)) = f from funext hp] at h
      exact h.symm
    rw [iteratedDeriv_succ, spectral_step (hd j) hp' hn,
      ih, pow_succ', mul_assoc]

def GevreyOne (f : ℝ → ℝ) (C L : ℝ) : Prop :=
  ContDiff ℝ ⊤ f ∧ Function.Periodic f period ∧
    ∀ k : ℕ, ∀ y ∈ Icc 0 period, ‖iteratedDeriv k f y‖ ≤ C * (k.factorial * L^k)

lemma GevreyOne.exp_bound (hf : GevreyOne f C L) (hC : 0 ≤ C) (hL : 0 < L)
    (hρ : 0 < ρ) (hsmall : 2*ρ*L ≤ 1/2) (n : ℤ) :
    Real.exp (2 * ρ * |(n:ℝ)|) * ‖spectral f n‖ ≤ 2*C := by
  have h0 (y : ℝ) (hy : y ∈ Icc 0 period) : ‖f y‖ ≤ C := by simpa using hf.2.2 0 y hy
  by_cases hn : n = 0
  · subst n
    simpa using (spectral_bound h0 0).trans (show C ≤ 2*C by linarith)
  have hsum := (NormedSpace.expSeries_div_hasSum_exp (2*ρ*|(n:ℝ)|)).mul_right ‖spectral f n‖
  rw [← Real.exp_eq_exp_ℝ] at hsum
  have hg := (hasSum_geometric_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)).mul_right C
  norm_num at hg
  refine hasSum_le (fun k => ?_) hsum hg
  have hq := spectral_bound (hf.2.2 k) n
  rw [spectral_iterate hf.1 hf.2.1 hn k] at hq
  calc
    _ = (2*ρ)^k / k.factorial * (|(n:ℝ)|^k * ‖spectral f n‖) := by rw [mul_pow]; ring
    _ ≤ (2*ρ)^k / k.factorial * (C * (k.factorial * L^k)) :=
      mul_le_mul_of_nonneg_left hq (by positivity)
    _ = (2*ρ*L)^k * C := by rw [mul_pow (2*ρ)]; field_simp
    _ ≤ _ := by gcongr

def decaySum (ρ : ℝ) := ∑' i : ℤ, Real.exp (-ρ*|(i:ℝ)|)

lemma summable_decaySum (hρ : 0 < ρ) :
    Summable (fun i : ℤ => Real.exp (-ρ*|(i:ℝ)|)) := by
  apply Summable.of_nat_of_neg <;>
    simpa [mul_comm] using Real.summable_exp_nat_mul_iff.mpr (neg_lt_zero.mpr hρ)

lemma spectral_sum (hf : GevreyOne f C L) (hs : Summable (spectral f)) (y : ℝ) :
    HasSum (fun i => AddCircle.fourier i (y : Circle) * spectral f i) (f y : ℂ) := by
  let g := fun x => (f x : ℂ)
  have hp : Function.Periodic g period := fun z => congrArg Complex.ofReal (hf.2.1 z)
  have he : g (0 + period) = g 0 := hp 0
  let u : C(Circle, ℂ) := ⟨AddCircle.liftIco period 0 g,
    AddCircle.liftIco_continuous he.symm (Complex.continuous_ofReal.comp hf.1.continuous).continuousOn⟩
  have hu : AddCircle.fourierCoeff u = spectral f := by
    funext n
    rw [spectral_integral, AddCircle.fourierCoeff_eq_intervalIntegral _ _ 0, zero_add]
    have hu' (z : ℝ) : u (z : Circle) = f z := AddCircle.liftIco_coe_apply_of_periodic hp 0 z
    simp_rw [hu', smul_eq_mul]
  have hh := AddCircle.hasSum_fourier_series_apply_of_summable (f := u) (hu.symm ▸ hs) (y : Circle)
  rw [hu, show u (y : Circle) = (f y : ℂ) from AddCircle.liftIco_coe_apply_of_periodic hp 0 y] at hh
  simpa only [smul_eq_mul, mul_comm] using hh

def weighted (ρ : ℝ) (f : ℝ → ℝ) (n : ℤ) :=
  spectral f n * Complex.exp ((ρ : ℂ) * |(n:ℝ)|)

def encode (ρ : ℝ) (f : ℝ → ℝ) := ∑' n : ℤ, putMode n (weighted ρ f n)

lemma GevreyOne.weighted_bound (hf : GevreyOne f C L) (hC : 0 ≤ C) (hL : 0 < L)
    (hρ : 0 < ρ) (hsmall : 2*ρ*L ≤ 1/2) (n : ℤ) :
    ‖weighted ρ f n‖ ≤ 2*C * Real.exp (-ρ*|(n:ℝ)|) := by
  rw [weighted, norm_mul, Complex.norm_exp]
  simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
  have hh := mul_le_mul_of_nonneg_right (hf.exp_bound hC hL hρ hsmall n)
    (Real.exp_pos (-ρ*|(n:ℝ)|)).le
  rw [mul_comm (Real.exp _), mul_assoc, ← Real.exp_add,
    show 2*ρ*|(n:ℝ)| + -ρ*|(n:ℝ)| = ρ*|(n:ℝ)| by ring] at hh
  exact hh

lemma GevreyOne.encode_control (hf : GevreyOne f C L) (hC : 0 ≤ C) (hL : 0 < L)
    (hρ : 0 < ρ) (hsmall : 2*ρ*L ≤ 1/2) :
    ‖encode ρ f‖ ≤ 2*C * decaySum ρ ∧
    ∀ y : ℝ, evaluator ρ y (encode ρ f) = (f y : ℂ) := by
  have hb (i : ℤ) : ‖putMode i (weighted ρ f i)‖ ≤ 2*C * Real.exp (-ρ*|(i:ℝ)|) := by
    unfold putMode
    rw [lp.singleContinuousLinearMap_apply, lp.norm_single (by norm_num)]
    exact hf.weighted_bound hC hL hρ hsmall i
  have hs := (summable_decaySum hρ).hasSum.mul_left (2*C)
  have hm : HasSum (fun i => putMode i (weighted ρ f i)) (encode ρ f) :=
    (Summable.of_norm_bounded hs.summable hb).hasSum
  refine ⟨hm.norm_le_of_bounded hs hb, ?_⟩
  intro y
  have hspec : Summable (spectral f) := by
    refine Summable.of_norm_bounded hs.summable fun i => ?_
    refine le_trans ?_ (hf.weighted_bound hC hL hρ hsmall i)
    rw [weighted, norm_mul, Complex.norm_exp]
    apply le_mul_of_one_le_right (norm_nonneg _)
    simp only [Real.one_le_exp_iff, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, zero_mul, sub_zero]
    positivity
  refine ((evaluator ρ y).hasSum hm).unique ((spectral_sum hf hspec y).congr_fun ?_)
  intro i
  rw [eval_single hρ, weighted, wave, fourier_wave, mul_assoc, ← Complex.exp_add]
  rw [show (ρ:ℂ) * |(i:ℝ)| + (-(ρ:ℂ) * |(i:ℝ)| + (i:ℂ)*y*Complex.I) =
    (i:ℂ)*y*Complex.I by ring, mul_comm]

end PrimePeriod.Converge
