-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Mathlib
public import PrimePeriod.ConvergeCore

@[expose] public section
noncomputable section

namespace PrimePeriod.Converge
open Set Metric Filter Topology
open scoped NNReal


/-! Uniform estimates for the nonlinear right hand sides of (convsys).
The ambient spaces carry max norms. We differentiate in the state alone at
fixed step and amplitude, so the linear term in the amplitude is harmless. -/

open scoped ContDiff

abbrev Arguments := ℂ × ℂ × State

def total (F : Nonlinearity) (q : Arguments) : State := F q.1 q.2.1 q.2.2

def Flat (F : Nonlinearity) (t : ℂ) : Prop :=
  F t 0 0 = 0 ∧ HasFDerivAt (F t 0) (0 : State →L[ℂ] State) 0

def stateD (F : Nonlinearity) (q : Arguments) := fderiv ℂ (F q.1 q.2.1) q.2.2

variable {F : Nonlinearity} {a t : ℂ}

lemma analytic_slice {q : Arguments} (h : AnalyticAt ℂ (total F) q) :
    AnalyticAt ℂ (Function.uncurry (F q.1)) q.2 :=
  h.comp (f := fun p => (q.1,p)) (analyticAt_const.prod analyticAt_id)

lemma analytic_state {q : Arguments} (h : AnalyticAt ℂ (total F) q) :
    AnalyticAt ℂ (F q.1 q.2.1) q.2.2 :=
  (analytic_slice h).comp (f := fun z => (q.2.1,z)) (analyticAt_const.prod analyticAt_id)

/-- Lipschitz dependence of the partial derivative in the state. -/
lemma stateD_smooth {k : ℕ∞ω} (h : AnalyticAt ℂ (total F) (a,0,0)) :
    ContDiffAt ℂ k (stateD F) (a,0,0) := by
  let i : State →L[ℂ] Arguments := (0 : State →L[ℂ] ℂ).prod
    ((0 : State →L[ℂ] ℂ).prod (ContinuousLinearMap.id ℂ State))
  have he : (fun q => (fderiv ℂ (total F) q).comp i) =ᶠ[𝓝 (a,0,0)] stateD F := by
    filter_upwards [h.eventually_analyticAt] with q hq
    have hi : HasFDerivAt (fun x => (q.1,q.2.1,x)) i q.2.2 :=
      (hasFDerivAt_const _ _).prodMk ((hasFDerivAt_const _ _).prodMk (hasFDerivAt_id _))
    exact (hq.differentiableAt.hasFDerivAt.comp _ hi).fderiv.symm
  exact (h.fderiv.contDiffAt.clm_comp (contDiffAt_const (c := i))).congr_of_eventuallyEq he.symm

lemma uniform_lip {S T : Set Arguments} {K : ℝ≥0} {R : ℝ}
    (h : LipschitzOnWith K (stateD F) T) (h₀ : Flat F t)
    (hd : ∀ q ∈ S, AnalyticAt ℂ (total F) q)
    (hg : ∀ s, ‖s‖ ≤ R → ∀ x, ‖x‖ ≤ R → (t,s,x) ∈ S ∩ T)
    {s : ℂ} (hs : ‖s‖ ≤ R) {r : ℝ} (hr : r ≤ R)
    {x y : State} (hx : ‖x‖ ≤ r) (hy : ‖y‖ ≤ r) :
    dist (F t s x) (F t s y) ≤ K * (‖s‖ + r) * dist x y := by
  have hr₀ := (norm_nonneg _).trans hx
  have hR := hr₀.trans hr
  have hz : stateD F (t,0,0) = 0 := h₀.2.fderiv
  have hzero := (hg 0 (by simpa using hR) 0 (by simpa using hR)).2
  rw [dist_eq_norm_sub, dist_eq_norm_sub]
  refine (convex_closedBall (0 : State) r).norm_image_sub_le_of_norm_fderiv_le
    (𝕜 := ℂ) (fun z hz => ?_) (fun z hzr => ?_) (mem_closedBall_zero_iff.mpr hy)
    (mem_closedBall_zero_iff.mpr hx)
  · exact (analytic_state (hd _ (hg s hs z ((mem_closedBall_zero_iff.mp hz).trans hr)).1)
      ).differentiableAt
  have hz' := mem_closedBall_zero_iff.mp hzr
  have hl := h.dist_le_mul (t,s,z) (hg s hs z (hz'.trans hr)).2 _ hzero
  rw [hz, dist_zero_right, Prod.dist_eq, dist_self, Prod.dist_eq,
      dist_zero_right, dist_zero_right] at hl
  exact hl.trans (mul_le_mul_of_nonneg_left (max_le (by positivity)
    (max_le (by linarith [norm_nonneg s]) (by linarith [norm_nonneg s]))) (by positivity))

theorem uniform_estimates (h : AnalyticAt ℂ (total F) (a,0,0))
    (h0 : ∀ᶠ t in 𝓝 a, Flat F t) :
    ∃ H R : ℝ, 0 < H ∧ 0 < R ∧ ∀ᶠ t in 𝓝 a, Estimates (F t) H R := by
  obtain ⟨K, T, hT, hK⟩ := (stateD_smooth (k := 1) h).exists_lipschitzOnWith
  obtain ⟨L, P, hP, hL⟩ := (h.contDiffAt (n := 1)).exists_lipschitzOnWith
  let S := {q | AnalyticAt ℂ (total F) q}
  have hS : S ∈ 𝓝 (a,0,0) := h.eventually_analyticAt
  obtain ⟨d, hd, hsub⟩ := Metric.nhds_basis_closedBall.mem_iff.mp
    (inter_mem (inter_mem hS hT) hP)
  let R := min d 1
  have hR : 0 < R := lt_min hd one_pos
  have h1 : R ≤ 1 := min_le_right _ _
  have hD : R ≤ d := min_le_left _ _
  let H : ℝ := K + (L : ℝ) + 1
  have hk : (K : ℝ) ≤ H := by unfold H; linarith [K.coe_nonneg, L.coe_nonneg]
  refine ⟨H, R, by unfold H; positivity, hR, ?_⟩
  filter_upwards [h0, closedBall_mem_nhds a hd] with t ht htd
  have hg (s : ℂ) (hs : ‖s‖ ≤ R) (x : State) (hx : ‖x‖ ≤ R) : (t,s,x) ∈ S ∩ T ∩ P := by
    refine hsub ?_
    rw [mem_closedBall, Prod.dist_eq, Prod.dist_eq, dist_zero_right, dist_zero_right]
    exact max_le (mem_closedBall.mp htd) (max_le (hs.trans hD) (hx.trans hD))
  have hl := @uniform_lip F t S T K R hK ht (fun q hq => hq)
    (fun s hs x hx => (hg s hs x hx).1)
  constructor
  · intro p hp
    exact (analytic_slice (F := F) (q := (t,p))
      (hg p.1 (mem_closedBall_zero_iff.mp hp.1) p.2
        (mem_closedBall_zero_iff.mp hp.2)).1.1).differentiableAt.differentiableWithinAt
  · intro s hs x hx
    have hn := norm_nonneg x
    have hsn := norm_nonneg s
    have h₁ := hl hs hx le_rfl (show ‖(0:State)‖ ≤ ‖x‖ by simp)
    rw [dist_zero_right] at h₁
    have h₂ := hL.dist_le_mul (t,s,0) (hg s hs 0 (by simpa using hR.le)).2
      (t,0,0) (hg 0 (by simpa using hR.le) 0 (by simpa using hR.le)).2
    simp only [total, ht.1, dist_zero_right, Prod.dist_eq, dist_self, max_eq_left hsn,
      max_eq_right hsn] at h₂
    have hh := dist_triangle (F t s x) (F t s 0) 0
    rw [dist_zero_right, dist_zero_right] at hh
    refine hh.trans ?_
    refine (add_le_add h₁ h₂).trans ?_
    unfold H
    nlinarith [mul_le_of_le_one_right (mul_nonneg K.coe_nonneg hsn) (hx.trans h1),
      mul_nonneg L.coe_nonneg (sq_nonneg ‖x‖)]
  · intro s hs r hr x hx y hy
    refine (hl hs hr hx hy).trans ?_
    have hr' := (norm_nonneg _).trans hx
    gcongr

end PrimePeriod.Converge
