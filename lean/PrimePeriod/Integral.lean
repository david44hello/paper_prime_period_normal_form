/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file licenses/LICENSE-TauCeti.
Authors: The Tau Ceti contributors
-/
module
-- Extracted from TauCeti/Analysis/Analytic/IntervalIntegral.lean.
-- Modified imports for Lean 4.37.1. See licenses/LICENSE-TauCeti.
public import Mathlib
/-!
# Averaging an analytic function over a family of contractions

Let `f` have the power series `p` on the ball of radius `r` about `c`, and let `L t`, for
`t ∈ [0, 1]`, be a continuous family of continuous linear maps of norm at most one. Then the
average `z ↦ ∫ t in 0..1, f (c + L t (z - c))` has a power series on the same ball, whose `n`-th
coefficient is the average of `p n` precomposed with `L t` in every slot
(`HasFPowerSeriesOnBall.intervalIntegral_comp`). In particular the average is analytic at `c`
(`AnalyticAt.intervalIntegral_comp`).

The scalar field `𝕜` may be any nontrivially normed field. The target space has normed-space
structures over `𝕜` and `ℝ` with commuting scalar actions; `𝕜` need not be an algebra over `ℝ`.

The typical use is the integral form of Hadamard's lemma: if `G (x, y)` vanishes on `y = y₀`, then
`G (x, y) = (y - y₀) • ∫ t in 0..1, ∂G/∂y (x, y₀ + t (y - y₀))`, and this lemma, applied with
`L t (x, y) = (x, t y)`, shows that the quotient is again analytic.
-/

@[expose] public section

open Set MeasureTheory intervalIntegral
open scoped ENNReal NNReal Interval

variable {𝕜 E F : Type*} [NontriviallyNormedField 𝕜] [NormedAddCommGroup E]
  [NormedSpace 𝕜 E] [NormedAddCommGroup F] [NormedSpace 𝕜 F] [NormedSpace ℝ F]
  [SMulCommClass 𝕜 ℝ F] [CompleteSpace F]

/-- If `f` has the power series `p` on the ball of radius `r` about `c`, and `L t` is a family of
continuous linear maps of norm at most one, continuous in `t ∈ [0, 1]`, then the average
`z ↦ ∫ t in 0..1, f (c + L t (z - c))` has on the same ball the power series whose `n`-th
coefficient is `∫ t in 0..1, p n ∘ (L t, …, L t)`. -/
theorem HasFPowerSeriesOnBall.intervalIntegral_comp {f : E → F}
    {p : FormalMultilinearSeries 𝕜 E F} {c : E} {r : ℝ≥0∞} (hf : HasFPowerSeriesOnBall f p c r)
    {L : ℝ → E →L[𝕜] E} (hL : ContinuousOn L (Icc 0 1)) (hL1 : ∀ t ∈ Icc (0 : ℝ) 1, ‖L t‖ ≤ 1) :
    HasFPowerSeriesOnBall (fun z ↦ ∫ t in (0 : ℝ)..1, f (c + L t (z - c)))
      (fun n ↦ ∫ t in (0 : ℝ)..1, (p n).compContinuousLinearMap fun _ ↦ L t) c r := by
  have hIoc : Ι (0 : ℝ) 1 = Ioc 0 1 := uIoc_of_le zero_le_one
  -- the coefficient family is continuous in `t`, hence integrable
  have hcont (n : ℕ) :
      ContinuousOn (fun t ↦ (p n).compContinuousLinearMap fun _ ↦ L t) (Icc 0 1) := by
    have := ((ContinuousMultilinearMap.compContinuousLinearMapContinuousMultilinear 𝕜
      (fun _ : Fin n ↦ E) (fun _ ↦ E) F).cont.comp_continuousOn
        (continuousOn_pi.2 fun _ ↦ hL)).clm_apply (continuousOn_const (c := p n))
    simpa using this
  have hint (n : ℕ) : IntervalIntegrable
      (fun t ↦ (p n).compContinuousLinearMap fun _ ↦ L t) volume 0 1 :=
    (hcont n).intervalIntegrable_of_Icc zero_le_one
  have hnorm (n : ℕ) : ‖∫ t in (0 : ℝ)..1, (p n).compContinuousLinearMap fun _ ↦ L t‖ ≤ ‖p n‖ := by
    have h : ∀ t ∈ Ι (0 : ℝ) 1, ‖(p n).compContinuousLinearMap fun _ ↦ L t‖ ≤ ‖p n‖ := by
      intro t ht
      rw [hIoc] at ht
      exact (p.norm_compContinuousLinearMap_le (L t) n).trans <|
        mul_le_of_le_one_right (norm_nonneg _) <|
          pow_le_one₀ (norm_nonneg _) (hL1 t (Ioc_subset_Icc_self ht))
    simpa using norm_integral_le_of_norm_le_const h
  refine ⟨hf.r_le.trans (FormalMultilinearSeries.radius_le_of_le hnorm), hf.r_pos, fun {y} hy ↦ ?_⟩
  simp only [add_sub_cancel_left]
  have hy' : (‖y‖₊ : ℝ≥0∞) < p.radius := by
    simpa [edist_zero_right, eNorm_eq_nnNorm] using lt_of_lt_of_le hy hf.r_le
  have happly (n : ℕ) : (∫ t in (0 : ℝ)..1, (p n).compContinuousLinearMap fun _ ↦ L t)
      (fun _ ↦ y) = ∫ t in (0 : ℝ)..1, p n fun _ ↦ L t y := by
    -- Evaluation is real-linear even when `𝕜` has no real algebra structure.
    let ev : ContinuousMultilinearMap 𝕜 (fun _ : Fin n ↦ E) F →L[ℝ] F :=
      (ContinuousMultilinearMap.applyAddHom (fun _ ↦ y)).toRealLinearMap
        (continuous_eval_const _)
    simpa [ev, AddMonoidHom.coe_toRealLinearMap, ContinuousMultilinearMap.applyAddHom] using
      (ev.intervalIntegral_comp_comm (hint n)).symm
  simp only [happly]
  -- dominated convergence, with the summable bound `‖p n‖ * ‖y‖ ^ n`
  have hLy : ∀ t ∈ Ι (0 : ℝ) 1, ‖L t y‖ ≤ ‖y‖ := fun t ht ↦
    ((L t).le_of_opNorm_le (hL1 t (Ioc_subset_Icc_self (hIoc ▸ ht))) y).trans (by simp)
  refine hasSum_integral_of_dominated_convergence (F := fun n t ↦ p n fun _ ↦ L t y)
    (f := fun t ↦ f (c + L t y)) (fun n _ ↦ ‖p n‖ * ‖y‖ ^ n) (fun n ↦ ?_)
    (fun n ↦ Filter.Eventually.of_forall fun t ht ↦ ?_)
    (Filter.Eventually.of_forall fun _ _ ↦ by simpa using p.summable_norm_mul_pow hy')
    intervalIntegrable_const (Filter.Eventually.of_forall fun t ht ↦ ?_)
  · rw [hIoc]
    refine ContinuousOn.aestronglyMeasurable ?_ measurableSet_Ioc
    exact ((p n).cont.comp_continuousOn (continuousOn_pi.2 fun _ ↦
      hL.clm_apply continuousOn_const)).mono Ioc_subset_Icc_self
  · exact (p n).le_opNorm_mul_pow_of_le
      ((pi_norm_le_iff_of_nonneg (norm_nonneg y)).2 fun _ ↦ hLy t ht)
  · refine hf.hasSum ?_
    simp only [Metric.mem_eball, edist_zero_right] at hy ⊢
    exact lt_of_le_of_lt (by simpa [eNorm_eq_nnNorm, ← NNReal.coe_le_coe] using hLy t ht) hy

/-- The average `z ↦ ∫ t in 0..1, f (c + L t (z - c))` of a function analytic at `c`, over a
family of continuous linear maps of norm at most one, continuous in `t ∈ [0, 1]`, is analytic
at `c`. -/
theorem AnalyticAt.intervalIntegral_comp {f : E → F} {c : E} (hf : AnalyticAt 𝕜 f c)
    {L : ℝ → E →L[𝕜] E} (hL : ContinuousOn L (Icc 0 1)) (hL1 : ∀ t ∈ Icc (0 : ℝ) 1, ‖L t‖ ≤ 1) :
    AnalyticAt 𝕜 (fun z ↦ ∫ t in (0 : ℝ)..1, f (c + L t (z - c))) c := by
  obtain ⟨p, r, hp⟩ := hf
  exact (hp.intervalIntegral_comp hL hL1).analyticAt

-- Adapted from Google DeepMind formal-papers, commit 829bf655c57354b315b04986a4be2a6d4e7388a4,
-- PaperLib/Analysis/ODE/Disconjugacy/Basic.lean. See licenses/LICENSE-PaperLib. Specialized to the unit interval.
namespace PrimePeriod
theorem analyticAt_integral_snd {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {g : E × ℝ → ℝ} {w₀ : E} {y₀ : ℝ} (hg : AnalyticAt ℝ g (w₀, y₀)) : AnalyticAt ℝ (fun p : E × ℝ ↦
      (p.2 - y₀) * ∫ s in (0 : ℝ)..1, g (p.1, y₀ + (p.2 - y₀) * s)) (w₀, y₀) := by
  let L : ℝ → (E × ℝ) →L[ℝ] (E × ℝ) := fun s ↦ (ContinuousLinearMap.fst ℝ E ℝ).prod 0 +
    s • (0 : (E × ℝ) →L[ℝ] E).prod (ContinuousLinearMap.snd ℝ E ℝ)
  have hL1 : ∀ s ∈ Icc (0 : ℝ) 1, ‖L s‖ ≤ 1 := by
    intro s hs
    refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v ↦ ?_
    simpa [L, Prod.norm_def, Real.norm_eq_abs, abs_mul] using max_le (norm_fst_le v)
      ((mul_le_mul_of_nonneg_right (abs_le.mpr ⟨by linarith [hs.1], hs.2⟩)
        (norm_nonneg v.2)).trans (by simpa using norm_snd_le v))
  have hc := hg.intervalIntegral_comp (L := L)
    (continuous_const.add (continuous_id.smul continuous_const)).continuousOn hL1
  rw [show (fun z : E × ℝ ↦ ∫ s in (0 : ℝ)..1, g ((w₀, y₀) + L s (z - (w₀, y₀)))) =
      fun z : E × ℝ ↦ ∫ s in (0 : ℝ)..1, g (z.1, y₀ + (z.2 - y₀) * s) from by
    ext z; congr 1; ext s; congr 1; ext <;> simp [L]; ring] at hc
  exact (analyticAt_snd.sub analyticAt_const).mul hc
end PrimePeriod
