/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file licenses/LICENSE-PaperLib.
Authors: Michael Brackx
-/
module
-- The compact-box lemma below is adapted from Michael Brackx's Clifford Analysis,
-- commit 8758034a34886c4ad38766695b010c6b1f3ad4e6, VariableLimitIntegral.lean.
-- Modified imports and namespace. See licenses/LICENSE-PaperLib for the Apache 2.0 license.
public import Mathlib
public import PrimePeriod.TransportInput
@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
namespace PrimePeriod
/-- Differentiation under the integral with fixed limits, for a kernel continuous with its
derivative on a compact box. -/
private theorem hasDerivAt_integral_param {k k' : ℝ → ℝ → ℝ} {u₀ ε α β : ℝ} (hε : 0 < ε)
    (hk : ContinuousOn (Function.uncurry k) (Metric.closedBall u₀ ε ×ˢ Icc α β))
    (hk' : ContinuousOn (Function.uncurry k') (Metric.closedBall u₀ ε ×ˢ Icc α β))
    (hd : ∀ u ∈ Metric.ball u₀ ε, ∀ s ∈ Icc α β, HasDerivAt (fun u => k u s) (k' u s) u)
    {c v : ℝ} (hc : c ∈ Icc α β) (hv : v ∈ Icc α β) :
    HasDerivAt (fun u => ∫ s in c..v, k u s) (∫ s in c..v, k' u₀ s) u₀ := by
  have hsub : uIcc c v ⊆ Icc α β := uIcc_subset_Icc hc hv
  have hsub' : uIoc c v ⊆ Icc α β := uIoc_subset_uIcc.trans hsub
  obtain ⟨M, hM⟩ :=
    ((isCompact_closedBall u₀ ε).prod isCompact_Icc).exists_bound_of_continuousOn hk'
  have hslice : ∀ {h : ℝ → ℝ → ℝ},
      ContinuousOn (Function.uncurry h) (Metric.closedBall u₀ ε ×ˢ Icc α β) →
        ∀ u ∈ Metric.closedBall u₀ ε, ContinuousOn (h u) (Icc α β) := fun hh u hu =>
    hh.comp (continuous_const.prodMk continuous_id : Continuous fun s : ℝ => (u, s)).continuousOn
      (fun s hs => ⟨hu, hs⟩)
  have hu₀ : u₀ ∈ Metric.closedBall u₀ ε := Metric.mem_closedBall_self hε.le
  refine (intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (bound := fun _ => M) (Metric.ball_mem_nhds u₀ hε) ?_ ?_ ?_ ?_ intervalIntegrable_const ?_).2
  · filter_upwards [Metric.ball_mem_nhds u₀ hε] with u hu
    exact ((hslice hk u (Metric.ball_subset_closedBall hu)).mono hsub').aestronglyMeasurable
      measurableSet_uIoc
  · exact ((hslice hk u₀ hu₀).mono hsub).intervalIntegrable
  · exact ((hslice hk' u₀ hu₀).mono hsub').aestronglyMeasurable measurableSet_uIoc
  · exact MeasureTheory.ae_of_all _ fun s hs u hu =>
      hM (u, s) ⟨Metric.ball_subset_closedBall hu, hsub' hs⟩
  · exact MeasureTheory.ae_of_all _ fun s hs u hu => hd u hu s (hsub' hs)

-- Copyright (C) Dave Goel 2026--now. See LICENSE.
theorem moving_integral : MovingIntegralRule := by
  intro g h gc hc hd hz
  let F := fun x y : ℝ ↦ ∫ s in (0:ℝ)..y, g x s
  let A := fun x y : ℝ ↦ ∫ s in (0:ℝ)..y, h x s
  have hA : Continuous (Function.uncurry A) := by
    have hh : Continuous (Function.uncurry (fun p : ℝ × ℝ ↦ h p.1)) :=
      hc.comp (f := fun x : (ℝ × ℝ) × ℝ ↦ (x.1.1,x.2)) (by fun_prop)
    exact intervalIntegral.continuous_parametric_intervalIntegral_of_continuous
      (μ := volume) (a₀ := 0) hh continuous_snd
  have hpc (x : ℝ) : Continuous (g x) :=
    gc.comp (f := fun y ↦ (x,y)) (continuous_const.prodMk continuous_id)
  have hqc (x : ℝ) : Continuous (h x) :=
    hc.comp (f := fun y ↦ (x,y)) (continuous_const.prodMk continuous_id)
  have dx (x y : ℝ) : HasDerivAt (fun t ↦ F t y) (A x y) x := by
    exact hasDerivAt_integral_param (k := g) (k' := h) (u₀ := x)
      (α := min 0 y) (β := max 0 y) (c := 0) (v := y) zero_lt_one
      gc.continuousOn hc.continuousOn (fun u _ s _ ↦ hd u s)
      (left_mem_uIcc) (right_mem_uIcc)
  have dy (x y : ℝ) : HasDerivAt (F x) (g x y) y :=
    intervalIntegral.integral_hasDerivAt_right ((hpc x).intervalIntegrable _ _)
      ((hpc x).stronglyMeasurableAtFilter _ _) (hpc x).continuousAt
  let lin : ℝ → (ℝ →L[ℝ] ℝ) := fun v ↦ ContinuousLinearMap.toSpanSingleton ℝ v
  have hl : Continuous lin := by
    have he : lin = fun t : ℝ ↦ t • ContinuousLinearMap.id ℝ ℝ := by
      ext x v
      simp [lin, mul_comm]
    rw [he]
    fun_prop
  let J := fun v : ℝ × ℝ ↦ (lin (A v.1 v.2)).coprod (lin (g v.1 v.2))
  have hj (v : ℝ × ℝ) : HasFDerivAt (Function.uncurry F) (J v) v :=
    (hasStrictFDerivAt_uncurry_coprod (f := F)
      (f₁ := fun x y ↦ lin (A x y)) (f₂ := fun x y ↦ lin (g x y))
      (Eventually.of_forall fun v ↦ (dx _ _).hasFDerivAt)
      (Eventually.of_forall fun v ↦ (dy _ _).hasFDerivAt)
      (hl.comp hA).continuousAt (hl.comp gc).continuousAt).hasFDerivAt
  have cJ : Continuous J := by
    have he : J = fun v : ℝ × ℝ ↦
        A v.1 v.2 • ContinuousLinearMap.fst ℝ ℝ ℝ +
        g v.1 v.2 • ContinuousLinearMap.snd ℝ ℝ ℝ := by
      funext v
      apply ContinuousLinearMap.ext
      intro w
      simp [J,lin,mul_comm]
    rw [he]
    exact (hA.smul continuous_const).add (gc.smul continuous_const)
  have cf : ContDiff ℝ 1 (Function.uncurry F) := by
    rw [contDiff_one_iff_fderiv]
    exact ⟨fun v ↦ (hj v).differentiableAt,
      (funext fun v ↦ (hj v).fderiv).symm ▸ cJ⟩
  let d : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ) :=
    (ContinuousLinearMap.fst ℝ ℝ ℝ).prod (ContinuousLinearMap.fst ℝ ℝ ℝ)
  intro W
  have he : W = Function.uncurry F - (Function.uncurry F ∘ d) := by
    funext v
    exact (intervalIntegral.integral_interval_sub_left
      ((hpc v.1).intervalIntegrable 0 v.2) ((hpc v.1).intervalIntegrable 0 v.1)).symm
  rw [he]
  refine ⟨cf.sub (cf.comp d.contDiff),?_⟩
  intro x y p
  rw [((hj (x,y)).sub ((hj (d (x,y))).comp (x,y) d.hasFDerivAt)).fderiv]
  rw [← intervalIntegral.integral_interval_sub_left
    ((hqc x).intervalIntegrable 0 y) ((hqc x).intervalIntegrable 0 x)]
  simp [J,lin,d,A,hz]
  <;> ring

end PrimePeriod
