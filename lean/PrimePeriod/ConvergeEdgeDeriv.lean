-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Mathlib
public import PrimePeriod.ConvergeImplicitEdge

@[expose] public section
noncomputable section

namespace PrimePeriod.Converge
open Set Metric Filter Topology
open scoped NNReal


/-! Analyticity of both partial derivatives and their values on s = 0. -/

section Partial

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

lemma partial_analytic {H : E × ℝ → ℝ} {x : E} (h : AnalyticAt ℝ H (x,0)) :
    AnalyticAt ℝ (fun z => deriv (fun r => H (z,r)) 0) x := by
  have hq : AnalyticAt ℝ (fun z : E => (z,(0:ℝ))) x := analyticAt_id.prod analyticAt_const
  have he : (fun z => deriv (fun r => H (z,r)) 0) =ᶠ[𝓝 x]
      (fun z => fderiv ℝ H (z,0) (0,1)) := by
    filter_upwards [hq.continuousAt.eventually h.eventually_analyticAt] with z hz
    have hd : HasDerivAt (fun r : ℝ => (z,r)) (0,1) 0 :=
      (hasDerivAt_const _ _).prodMk (hasDerivAt_id' _)
    exact (hz.differentiableAt.hasFDerivAt.comp_hasDerivAt
      (f := fun r : ℝ => (z,r)) 0 hd).deriv
  exact (analyticAt_congr he).mpr
    (((ContinuousLinearMap.apply ℝ ℝ ((0,1) : E × ℝ)).analyticAt _).comp
      (h.fderiv.comp (f := fun z => (z,0)) hq))

lemma mixed (H : E → ℝ) (h : AnalyticAt ℝ H 0) (v w : E) :
    HasDerivAt (fun z : ℝ => deriv (fun r : ℝ => H (z • v + r • w)) 0)
      (fderiv ℝ (fderiv ℝ H) 0 v w) 0 := by
  have hv : HasDerivAt (fun z : ℝ => z • v) v 0 := by
    simpa using (hasDerivAt_id' (0:ℝ)).smul_const v
  have hc := h.fderiv.differentiableAt.hasFDerivAt.comp_hasDerivAt_of_eq
    (0:ℝ) hv (by simp)
  have he : (fun z : ℝ => deriv (fun r : ℝ => H (z • v + r • w)) 0) =ᶠ[𝓝 0]
      (fun z : ℝ => fderiv ℝ H (z • v) w) := by
    have ht : Tendsto (fun z : ℝ => z • v) (𝓝 0) (𝓝 0) := by
      simpa using hv.continuousAt.tendsto
    filter_upwards [ht.eventually h.eventually_analyticAt] with z hz
    have hw : HasDerivAt (fun r : ℝ => z • v + r • w) w 0 := by
      simpa using (((hasDerivAt_id' (0:ℝ)).smul_const w).const_add (z • v))
    exact (hz.differentiableAt.hasFDerivAt.comp_hasDerivAt_of_eq (0:ℝ) hw (by simp)).deriv
  exact ((ContinuousLinearMap.apply ℝ ℝ w).hasFDerivAt.comp_hasDerivAt 0 hc
    ).congr_of_eventuallyEq he

lemma commute_partials {H : ℝ × ℝ → ℝ} (h : AnalyticAt ℝ H 0) :
    deriv (fun d => deriv (fun u => H (u,d)) 0) 0 =
    deriv (fun u => deriv (fun d => H (u,d)) 0) 0 := by
  have h₁ := (mixed H h (0,1) (1,0)).deriv
  have h₂ := (mixed H h (1,0) (0,1)).deriv
  have he (a b : ℝ) : a • ((0,1) : ℝ × ℝ) + b • ((1,0) : ℝ × ℝ) = (b,a) := by
    ext <;> simp
  have he' (a b : ℝ) : a • ((1,0) : ℝ × ℝ) + b • ((0,1) : ℝ × ℝ) = (a,b) :=
    (add_comm _ _).trans (he _ _)
  simp only [he] at h₁
  simp only [he'] at h₂
  exact h₁.trans ((h.contDiffAt.isSymmSndFDerivAt_of_omega _ _).trans h₂.symm)

variable {L : Edge} {lam : ℝ} {x : E} {Y T S U D : E → ℝ}

lemma cost_analytic (h : AnalyticAt ℝ (edgeMap L)
    (Y x + U x,D x,S x * Real.exp (lam * U x),T x))
    (hy : AnalyticAt ℝ Y x) (ht : AnalyticAt ℝ T x) (hs : AnalyticAt ℝ S x)
    (hu : AnalyticAt ℝ U x) (hd : AnalyticAt ℝ D x) :
    AnalyticAt ℝ (fun z => cost L lam (Y z) (T z) (S z) (U z) (D z)) x := by
  exact h.comp (f := fun z => (Y z + U z,D z,S z * Real.exp (lam*U z),T z))
    ((hy.fun_add hu).prod (hd.prod ((hs.fun_mul (analyticAt_const.fun_mul hu).rexp').prod ht)))

lemma partials_analytic (h : AnalyticAt ℝ (edgeMap L)
    (Y x + U x,D x,S x * Real.exp (lam * U x),T x))
    (hy : AnalyticAt ℝ Y x) (ht : AnalyticAt ℝ T x) (hs : AnalyticAt ℝ S x)
    (hu : AnalyticAt ℝ U x) (hd : AnalyticAt ℝ D x) :
    AnalyticAt ℝ (fun z => momentumAt L lam (Y z) (T z) (S z) (U z) (D z)) x ∧
    AnalyticAt ℝ (fun z => forceAt L lam (Y z) (T z) (S z) (U z) (D z)) x := by
  have hd' : AnalyticAt ℝ (fun q : E × ℝ =>
      cost L lam (Y q.1) (T q.1) (S q.1) (U q.1) (D q.1 + q.2)) (x,0) :=
    cost_analytic (by simpa using h) (hy.comp analyticAt_fst) (ht.comp analyticAt_fst)
      (hs.comp analyticAt_fst) (hu.comp analyticAt_fst) ((hd.comp analyticAt_fst).fun_add analyticAt_snd)
  have hu' : AnalyticAt ℝ (fun q : E × ℝ =>
      cost L lam (Y q.1) (T q.1) (S q.1) (U q.1 + q.2) (D q.1)) (x,0) :=
    cost_analytic (by simpa using h) (hy.comp analyticAt_fst) (ht.comp analyticAt_fst)
      (hs.comp analyticAt_fst) ((hu.comp analyticAt_fst).fun_add analyticAt_snd) (hd.comp analyticAt_fst)
  constructor
  · have he := partial_analytic hd'
    simp only [deriv_comp_const_add, add_zero] at he
    exact he.fun_neg
  have he := partial_analytic hu'
  have heq (z : E) : deriv (fun r => cost L lam (Y z) (T z) (S z) (U z+r) (D z)) 0 =
      deriv (fun r => cost L lam (Y z) (T z) (S z) r (D z)) (U z) := by
    simpa only [add_zero] using deriv_comp_const_add
      (fun r => cost L lam (Y z) (T z) (S z) r (D z)) (U z) 0
  simp only [heq] at he
  exact he.fun_neg

end Partial

variable {L : Edge} {I : Set ℝ} {t : ℝ}

lemma Admissible_momentum (h : Admissible L I) (ht : t ∈ I) (lam y u : ℝ) :
    momentumAt L lam y t 0 u 0 = 0 := by
  have he : cost L lam y t 0 u = fun d => L (y+u) d 0 t := by funext d; simp [cost]
  simp [momentumAt, he, (h t ht (y+u)).2.2.2.1]

lemma Admissible_force (h : Admissible L I) (ht : t ∈ I) (lam y u : ℝ) :
    forceAt L lam y t 0 u 0 = 0 := by
  have he : (fun w => cost L lam y t 0 w 0) = (fun _ => 0) := by
    funext w
    simpa [cost] using (h t ht (y+w)).2.2.1
  simp [forceAt, he]

lemma Admissible_curvature (h : Admissible L I) (ht : t ∈ I) (y : ℝ) :
    0 < curvature L y t := neg_pos.mpr (h t ht y).2.2.2.2

lemma momentum_deriv (L : Edge) (lam y t : ℝ) :
    deriv (fun d => momentumAt L lam y t 0 0 d) 0 = curvature L y t := by
  have he : cost L lam y t 0 0 = fun d => L y d 0 t := by funext d; simp [cost]
  simp [momentumAt, he, curvature, iteratedDeriv_succ]

lemma force_deriv (h : Admissible L I) (ht : t ∈ I) (lam y : ℝ) :
    deriv (fun d => forceAt L lam y t 0 0 d) 0 = 0 := by
  let H := fun q : ℝ × ℝ => cost L lam y t 0 q.1 q.2
  have ha : AnalyticAt ℝ H 0 :=
    cost_analytic (by simpa using (h t ht y).1) analyticAt_const analyticAt_const
      analyticAt_const analyticAt_fst analyticAt_snd
  have he : (fun u => deriv (fun d => H (u,d)) 0) = fun _ => 0 := by
    funext u
    simpa [H,cost] using (h t ht (y+u)).2.2.2.1
  change deriv (fun d => -deriv (fun u => H (u,d)) 0) 0 = 0
  rw [deriv.fun_neg, commute_partials ha, he]
  simp

end PrimePeriod.Converge
