-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Mathlib

@[expose] public section
noncomputable section

namespace PrimePeriod.Converge
open Set Metric Filter Topology
open scoped NNReal


/-! Joint analyticity from a uniform geometric coefficient bound. Factor the sum
as the evaluation of an analytic operator-valued function of s on an analytic
ℓ¹-valued function of t. This avoids any separate analyticity assumption. -/

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]

abbrev CoeffSpace (E : Type*) [NormedAddCommGroup E] := lp (fun _ : ℕ => E) 1

def insertCoeff (E : Type*) [NormedAddCommGroup E] [NormedSpace ℂ E] (j : ℕ) :
    E →L[ℂ] CoeffSpace E := lp.singleContinuousLinearMap ℂ (fun _ : ℕ => E) 1 j

def readCoeff (E : Type*) [NormedAddCommGroup E] [NormedSpace ℂ E] (j : ℕ) :
    CoeffSpace E →L[ℂ] E := lp.evalCLM ℂ (fun _ : ℕ => E) 1 j

omit [CompleteSpace E] in
lemma readCoeff_bound (j : ℕ) : ‖readCoeff E j‖ ≤ 1 := by
  apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
  intro x
  rw [one_mul]
  exact lp.norm_apply_le_norm (by norm_num) x j

variable {U : Set ℂ} {A D : ℝ} {w : ℕ → ℂ → E}

/-- Local uniform convergence with an actual jointly analytic sum. -/
theorem joint_series (hU : IsOpen U) (hw : ∀ j, DifferentiableOn ℂ (w j) U)
    (_hA : 0 < A) (hD : 0 < D) (hb : ∀ j t, t ∈ U → ‖w j t‖ ≤ A * D^j) :
    ∃ f : ℂ × ℂ → E, AnalyticOnNhd ℂ f (U ×ˢ ball 0 (1/(4*D))) ∧
      ∀ t ∈ U, ∀ s ∈ ball (0 : ℂ) (1/(4*D)), HasSum (fun j => s^j • w j t) (f (t,s)) := by
  let b : ℂ := ((2 * D : ℝ) : ℂ)
  have bn : ‖b‖ = 2 * D := by
    rw [show b = ((2 * D : ℝ) : ℂ) from rfl, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (by positivity)]
  have b₀ := norm_pos_iff.mp (show 0 < ‖b‖ by rw [bn]; positivity)
  let row := fun j t => insertCoeff E j ((b⁻¹)^j • w j t)
  let col := fun (j : ℕ) (s : ℂ) => (s*b)^j • readCoeff E j
  let V := ball (0 : ℂ) (1/(4*D))
  have geom := summable_geometric_of_lt_one (by norm_num : (0 : ℝ) ≤ 1/2) (by norm_num)
  have rb (j : ℕ) (t : ℂ) (ht : t ∈ U) : ‖row j t‖ ≤ A * (1/2 : ℝ)^j := by
    dsimp only [row, insertCoeff]
    rw [lp.singleContinuousLinearMap_apply, lp.norm_single (by norm_num), norm_smul,
      norm_pow, norm_inv, bn]
    refine (mul_le_mul_of_nonneg_left (hb j t ht) (by positivity)).trans ?_
    rw [mul_left_comm, ← mul_pow, show (2 * D)⁻¹ * D = 1/2 by field_simp]
  have cb (j : ℕ) (s : ℂ) (hs : s ∈ V) : ‖col j s‖ ≤ (1/2 : ℝ)^j := by
    rw [show col j s = (s*b)^j • readCoeff E j from rfl, norm_smul, norm_pow, norm_mul, bn]
    have hs' := (lt_div_iff₀ (by positivity : 0 < 4 * D)).mp (mem_ball_zero_iff.mp hs)
    exact (mul_le_of_le_one_right (by positivity) (readCoeff_bound j)).trans
      (pow_le_pow_left₀ (by positivity) (by linarith) _)
  let rows := fun t => ∑' j, row j t
  let cols := fun s => ∑' j, col j s
  have ar : AnalyticOnNhd ℂ rows U := by
    refine (Complex.differentiableOn_tsum_of_summable_norm (geom.mul_left A) ?_ hU rb
      ).analyticOnNhd hU
    intro j
    exact (insertCoeff E j).differentiable.comp_differentiableOn
      (differentiableOn_const _ |>.smul (hw j))
  have ac : AnalyticOnNhd ℂ cols V := by
    refine (Complex.differentiableOn_tsum_of_summable_norm geom ?_ isOpen_ball cb
      ).analyticOnNhd isOpen_ball
    intro j
    unfold col
    fun_prop
  refine ⟨fun p => cols p.2 (rows p.1), ?_, ?_⟩
  · intro p hp
    have hc : AnalyticAt ℂ (fun q : ℂ × ℂ => cols q.2) p := (ac _ hp.2).comp analyticAt_snd
    have hr : AnalyticAt ℂ (fun q : ℂ × ℂ => rows q.1) p := (ar _ hp.1).comp analyticAt_fst
    exact ((ContinuousLinearMap.id ℂ (CoeffSpace E →L[ℂ] E)).analyticAt_bilinear
      (cols p.2, rows p.1)).comp₂ hc hr
  intro t ht s hs
  have hr : HasSum (fun j => row j t) (rows t) :=
    (Summable.of_norm_bounded (geom.mul_left A) (fun j => rb j t ht)).hasSum
  have hc : HasSum (fun j => col j s) (cols s) :=
    (Summable.of_norm_bounded geom (fun j => cb j s hs)).hasSum
  have read (j : ℕ) : readCoeff E j (rows t) = b⁻¹^j • w j t := by
    refine ((readCoeff E j).hasSum hr).unique ?_
    have hj : readCoeff E j (row j t) = b⁻¹^j • w j t := lp.single_apply_self 1 j _
    rw [← hj]
    refine hasSum_single j (fun i hi => ?_)
    exact lp.single_apply_ne (E := fun _ : ℕ => E) 1 i _ (Ne.symm hi)
  refine ((ContinuousLinearMap.apply ℂ E (rows t)).hasSum hc).congr_fun ?_
  intro j
  symm
  change (s*b)^j • readCoeff E j (rows t) = _
  rw [read, smul_smul, ← mul_pow, mul_assoc, mul_inv_cancel₀ b₀, mul_one]

end PrimePeriod.Converge
