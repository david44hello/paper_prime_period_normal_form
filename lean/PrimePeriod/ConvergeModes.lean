-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Mathlib
public import PrimePeriod.Division
public import PrimePeriod.ConvergeLegendre

@[expose] public section
noncomputable section

namespace PrimePeriod.Converge
open Set Metric Filter Topology
open scoped NNReal


/-! Relating the real scalar step coefficients to the raw data in
FormalSolution. No common complex neighborhood of the scalar coefficients
is assumed. -/

abbrev Row := ℝ → ℝ → ℝ
abbrev Rows := ℕ → Row

def modes (ρ : ℝ) (u : Row) (t : ℝ) (n : ℤ) : ℂ :=
  Division.coeff u n t * Complex.exp ((ρ : ℂ) * |(n:ℝ)|)

def rawData (ρ : ℝ) (u p : Rows) : FormalData :=
  fun j t => (modes ρ (u j) t, modes ρ (p j) t)

variable {ρ t : ℝ} {I : Set ℝ} {u : Row} {x : B}

lemma mode_continuous (ho : IsOpen I) (hu : Division.Regular I u)
    (ht : t ∈ I) (ρ : ℝ) (n : ℤ) : ContinuousAt (fun r => modes ρ u r n) t := by
  have hc : ContinuousOn (Division.coeff u n) I :=
    continuousOn_iff_continuous_domRestrict.mpr (Division.coeff_continuous hu n)
  exact (hc.continuousAt (ho.mem_nhds ht)).mul continuousAt_const

lemma mode_eval (hρ : 0 < ρ) (ho : IsOpen I) (hu : Division.Regular I u)
    (ht : t ∈ I) (hx : ∀ i, x i = modes ρ u t i) (y : ℝ) :
    evaluator ρ y x = (u y t : ℂ) := by
  rw [← phase_eq hρ, ← Division.series_eq hu ht (Division.input_decay ho hu ht)]
  apply tsum_congr
  intro i
  rw [hx, modes, wave, mul_assoc, ← Complex.exp_add, Division.wave]
  rw [show (ρ:ℂ) * |(i:ℝ)| + (-(ρ:ℂ) * |(i:ℝ)| + (i:ℂ)*y*Complex.I) =
    Complex.I * (i:ℂ) * y by ring, mul_comm]

lemma mode_of_eval (hρ : 0 < ρ) (h : ∀ y : ℝ, evaluator ρ y x = (u y t : ℂ)) (n : ℤ) :
    x n = modes ρ u t n := by
  have he := extract_coeff hρ x n
  have hw (y : ℝ) : AddCircle.fourier (-n) (y : Circle) = Division.wave (-n) y :=
    Division.wave_fourier _ _
  simp_rw [hw, h] at he
  change unweight ρ x n = Division.coeff u n t at he
  rw [modes, ← he, unweight, mul_assoc, ← Complex.exp_add, neg_mul, neg_add_cancel,
    Complex.exp_zero, mul_one]

lemma coeff_difference (hu : Division.Regular I u) (ht : t ∈ I) (n : ℤ) (d : ℝ) :
    Division.coeff (fun y t => u (y+d) t - u y t) n t =
      (Division.wave n d - 1) * Division.coeff u n t := by
  have h₁ : Continuous (fun y : ℝ => Division.wave (-n) y * (u (y+d) t : ℂ)) :=
    (by unfold Division.wave; fun_prop : Continuous (fun y : ℝ => Division.wave (-n) y)).mul
      (Complex.continuous_ofReal.comp ((hu.cont ht).comp (continuous_id.add continuous_const)))
  have h₂ : Continuous (fun y : ℝ => Division.wave (-n) y * (u y t : ℂ)) :=
    (by unfold Division.wave; fun_prop : Continuous (fun y : ℝ => Division.wave (-n) y)).mul
      (Complex.continuous_ofReal.comp (hu.cont ht))
  rw [sub_mul, one_mul, ← Division.shear_coeff hu ht n d]
  unfold Division.coeff
  simp only [Complex.ofReal_sub, mul_sub]
  rw [intervalIntegral.integral_sub (h₁.intervalIntegrable _ _) (h₂.intervalIntegrable _ _),
    smul_sub]

lemma forward_modes (hρ : 0 < ρ) (hu : Division.Regular I u) (ht : t ∈ I)
    (h : ∀ y : ℝ, evaluator ρ y x = ((u (y+t) t - u y t : ℝ) : ℂ)) (n : ℤ) :
    forward t n * modes ρ u t n = x n := by
  rw [mode_of_eval (u := fun y r => u (y+t) r - u y r) (t := t) hρ h n,
    modes, modes, coeff_difference hu ht, mul_assoc, forward, Division.wave]
  rw [show (n:ℂ)*t*Complex.I = Complex.I*n*t by ring]

lemma backward_modes (hρ : 0 < ρ) (hu : Division.Regular I u) (ht : t ∈ I)
    (h : ∀ y : ℝ, evaluator ρ y x = ((u y t - u (y-t) t : ℝ) : ℂ)) (n : ℤ) :
    backward t n * modes ρ u t n = x n := by
  have he (y : ℝ) : evaluator ρ y (-x) = ((u (y+ -t) t - u y t : ℝ) : ℂ) := by
    rw [map_neg,h,← Complex.ofReal_neg, neg_sub, sub_eq_add_neg y t]
  have hz := mode_of_eval (u := fun y r => u (y+ -t) r - u y r) (t := t) hρ he n
  change -x n = _ at hz
  rw [modes, coeff_difference hu ht, mul_assoc, Division.wave, Complex.ofReal_neg] at hz
  rw [backward,modes,Int.cast_neg, show -(n:ℂ)*t*Complex.I = Complex.I*n*(-(t:ℂ)) by ring]
  linear_combination hz

end PrimePeriod.Converge
