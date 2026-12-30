-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Mathlib
public import PrimePeriod.ConvergeDivision

@[expose] public section
noncomputable section

namespace PrimePeriod.Converge
open Set Metric Filter Topology
open scoped NNReal


/-! Evaluation of weighted coefficients on a complex phase strip. -/

def wave (ρ : ℝ) (l : ℤ) (y : ℂ) :=
  Complex.exp (-(ρ : ℂ) * |(l : ℝ)| + (l : ℂ) * y * Complex.I)

def phase (ρ : ℝ) (v : B) (y : ℝ) : ℂ := ∑' l : ℤ, v l * wave ρ l y

def strip (ρ : ℝ) : Set ℂ := {y | |y.im| < ρ / 2}

def evaluator (ρ : ℝ) (y : ℂ) : B →L[ℂ] ℂ := ∑' l : ℤ, wave ρ l y • mode l

variable {ρ : ℝ}

lemma wave_majorant (hρ : 0 < ρ) :
    Summable fun l : ℤ => Real.exp (|(l : ℝ)| * (-ρ / 2)) := by
  have h := Real.summable_exp_nat_mul_iff.mpr (show -ρ / 2 < 0 by linarith)
  apply Summable.of_nat_of_neg <;> simpa using h

lemma wave_bound (l : ℤ) (y : ℂ) (hy : y ∈ strip ρ) :
    ‖wave ρ l y • mode l‖ ≤ Real.exp (|(l : ℝ)| * (-ρ / 2)) := by
  have hm : ‖mode l‖ ≤ 1 := by
    apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
    intro x
    rw [one_mul]
    exact lp.norm_apply_le_norm (by norm_num) x l
  rw [norm_smul]
  refine (mul_le_of_le_one_right (norm_nonneg _) hm).trans ?_
  rw [wave, Complex.norm_exp, Real.exp_le_exp]
  simp only [Complex.add_re, Complex.mul_re, Complex.mul_im, Complex.neg_re, Complex.neg_im,
    Complex.ofReal_re, Complex.ofReal_im, Complex.intCast_re, Complex.intCast_im,
    Complex.I_re, Complex.I_im]
  have he := neg_le_abs ((l : ℝ) * y.im)
  rw [abs_mul] at he
  change |y.im| < ρ / 2 at hy
  nlinarith [mul_le_mul_of_nonneg_left hy.le (abs_nonneg (l : ℝ))]

theorem evaluator_analytic (hρ : 0 < ρ) : AnalyticOnNhd ℂ (evaluator ρ) (strip ρ) := by
  have ho : IsOpen (strip ρ) :=
    isOpen_lt Complex.continuous_im.abs continuous_const
  have hd (l : ℤ) : DifferentiableOn ℂ (fun y => wave ρ l y • mode l) (strip ρ) := by
    unfold wave
    fun_prop
  exact (Complex.differentiableOn_tsum_of_summable_norm (wave_majorant hρ) hd ho
    wave_bound).analyticOnNhd ho

theorem phase_hasSum (hρ : 0 < ρ) (v : B) (y : ℝ) :
    HasSum (fun l => v l * wave ρ l y) (evaluator ρ y v) := by
  have hy : (y : ℂ) ∈ strip ρ := by simpa [strip] using half_pos hρ
  have h : HasSum (fun l => wave ρ l y • mode l) (evaluator ρ y) :=
    (Summable.of_norm_bounded (wave_majorant hρ) (fun l => wave_bound l y hy)).hasSum
  refine ((ContinuousLinearMap.apply ℂ ℂ v).hasSum h).congr_fun ?_
  intro l
  exact mul_comm _ _

lemma phase_eq (hρ : 0 < ρ) (v : B) (y : ℝ) :
    phase ρ v y = evaluator ρ y v := (phase_hasSum hρ v y).tsum_eq

/-- Joint holomorphy in phase and both parameters. -/
theorem phase_analytic (hρ : 0 < ρ) {V : Set (ℂ × ℂ)} {v : ℂ × ℂ → B}
    (hv : AnalyticOnNhd ℂ v V) :
    AnalyticOnNhd ℂ (fun q : ℂ × ℂ × ℂ => evaluator ρ q.1 (v q.2)) (strip ρ ×ˢ V) := by
  intro q hq
  have he : AnalyticAt ℂ (fun p : ℂ × ℂ × ℂ => evaluator ρ p.1) q :=
    (evaluator_analytic hρ q.1 hq.1).comp analyticAt_fst
  have hf : AnalyticAt ℂ (fun p : ℂ × ℂ × ℂ => v p.2) q := (hv q.2 hq.2).comp analyticAt_snd
  exact ((ContinuousLinearMap.id ℂ (B →L[ℂ] ℂ)).analyticAt_bilinear
    (evaluator ρ q.1, v q.2)).comp₂ he hf

lemma wave_add (l : ℤ) (y t : ℝ) :
    wave ρ l (y+t : ℝ) = wave ρ l y * Complex.exp ((l : ℂ) * t * Complex.I) := by
  unfold wave
  rw [Complex.ofReal_add, ← Complex.exp_add]
  congr 1
  ring

theorem phase_periodic (v : B) : Function.Periodic (phase ρ v) (2 * Real.pi) := by
  intro y
  unfold phase
  apply tsum_congr
  intro l
  rw [wave_add, show (l : ℂ) * ((2 * Real.pi : ℝ) : ℂ) * Complex.I =
    (l : ℂ) * (2 * Real.pi * Complex.I) by push_cast; ring, Complex.exp_int_mul_two_pi_mul_I,
    mul_one]

/-- A mode identity becomes the actual consecutive difference on real phases. -/
theorem phase_difference (hρ : 0 < ρ) {w x : B} {t : ℝ}
    (h : ∀ l, forward t l * w l = x l) (y : ℝ) :
    phase ρ w (y+t) - phase ρ w y = phase ρ x y := by
  rw [phase_eq hρ, phase_eq hρ, phase_eq hρ]
  refine ((phase_hasSum hρ w (y+t)).sub (phase_hasSum hρ w y)).unique
    ((phase_hasSum hρ x y).congr_fun ?_)
  intro l
  rw [wave_add, ← h l, forward]
  ring

end PrimePeriod.Converge
