-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Mathlib
public import PrimePeriod.RigidityCompact

@[expose] public section
noncomputable section
namespace PrimePeriod.Rigidity

open Filter Set Real PrimePeriod.Crossing
open scoped Topology

variable {μ T c L : ℝ} {V H W v : ℝ → ℝ} {b : ℝ → ℝ → ℝ}

theorem dy_eq {x y : ℝ} (hb : AnalyticAt ℝ (Function.uncurry b) (x,y)) :
    deriv (b x) y = fderiv ℝ (Function.uncurry b) (x,y) (0,1) :=
  (hb.differentiableAt.hasFDerivAt.comp_hasDerivAt y
    ((hasDerivAt_const y x).prodMk (hasDerivAt_id' y))).deriv

theorem da_eq {x y : ℝ} (hb : AnalyticAt ℝ (Function.uncurry b) (x,y)) :
    variation b x y = fderiv ℝ (Function.uncurry b) (x,y) (1,0) := by
  have h := hb.differentiableAt.hasFDerivAt.comp_hasDerivAt x
    ((hasDerivAt_id' x).prodMk (hasDerivAt_const x y))
  exact h.deriv

theorem analytic_dy {x y : ℝ} (hb : AnalyticAt ℝ (Function.uncurry b) (x,y)) :
    AnalyticAt ℝ (Function.uncurry (fun t => deriv (b t))) (x,y) := by
  let e := ContinuousLinearMap.apply ℝ ℝ ((0,1) : ℝ × ℝ)
  refine ((e.analyticAt _).comp hb.fderiv).congr ?_
  filter_upwards [hb.eventually_analyticAt] with p hp
  exact (dy_eq (x := p.1) (y := p.2) hp).symm

set_option maxHeartbeats 500000 in
theorem mixed {x y : ℝ} (hb : AnalyticAt ℝ (Function.uncurry b) (x,y)) :
    HasDerivAt (variation b x) (variation (fun a => deriv (b a)) x y) y := by
  let f := Function.uncurry b
  let g := fderiv ℝ f
  have hd := hb.fderiv.differentiableAt.hasFDerivAt
  have ha := (hd.comp_hasDerivAt y
    ((hasDerivAt_const y x).prodMk (hasDerivAt_id' y))).clm_apply
    (hasDerivAt_const y ((1,0) : ℝ × ℝ))
  have hc := (hd.comp_hasDerivAt x
    ((hasDerivAt_id' x).prodMk (hasDerivAt_const x y))).clm_apply
    (hasDerivAt_const x ((0,1) : ℝ × ℝ))
  have hj : (fun t => (g (x,t)) (1,0)) =ᶠ[𝓝 y] variation b x := by
    filter_upwards [(continuous_const.prodMk continuous_id').continuousAt.eventually
      hb.eventually_analyticAt] with t ht
    exact (da_eq (b := b) (x := x) (y := t) ht).symm
  have hk : (fun t => (g (t,y)) (0,1)) =ᶠ[𝓝 x] (fun t => deriv (b t) y) := by
    filter_upwards [(continuous_id'.prodMk continuous_const).continuousAt.eventually
      hb.eventually_analyticAt] with t ht
    exact (dy_eq (b := b) (x := t) (y := y) ht).symm
  have hsymm := hb.contDiffAt.isSymmSndFDerivAt_of_omega (0,1) (1,0)
  simp only [map_zero,add_zero,Function.comp_apply] at ha hc
  rw [hsymm] at ha
  change HasDerivAt (variation b x) (deriv (fun t => deriv (b t) y) x) y
  rw [← hk.deriv_eq]
  have hv : deriv (fun t => (g (t,y)) (0,1)) x = _ := hc.deriv
  rw [hv]
  exact ha.congr_of_eventuallyEq hj.symm

theorem Regular.u_analytic (hr : Regular μ T V H W) (x y : ℝ) :
    AnalyticAt ℝ (Function.uncurry (U μ V H W)) (x,y) := by
  have hv := (hr.hV y).comp (f := Prod.snd) (analyticAt_snd (𝕜 := ℝ) (p := (x,y)))
  have hw := (hr.hW y).comp (f := Prod.snd) (analyticAt_snd (𝕜 := ℝ) (p := (x,y)))
  have hh := (hr.hH y).comp (f := Prod.snd) (analyticAt_snd (𝕜 := ℝ) (p := (x,y)))
  have he : AnalyticAt ℝ (fun p : ℝ × ℝ => exp (μ*(p.2-p.1))) (x,y) :=
    (analyticAt_const.mul (analyticAt_snd.sub analyticAt_fst)).rexp'
  exact (hv.add (he.mul hw)).add (((he.pow 2).mul hh).div analyticAt_const (by norm_num))

theorem Extremal.accel (h : Extremal μ T c V H W v) (x : ℝ) :
    HasDerivAt (deriv v) (deriv (U μ V H W x) (Y v x)) x := by
  have hfun : deriv v = fun t => deriv (Y v) t - 1 := by
    funext t
    have hd : deriv (Y v) t = 1 + deriv v t :=
      ((hasDerivAt_id' t).fun_add (h.smooth.differentiable (by norm_num) t).hasDerivAt).deriv
    rw [hd,add_sub_cancel_left]
  rw [hfun]
  exact (h.equation x).sub_const 1

/-- The normalized shooting derivative solves the true Jacobi equation. -/
theorem family_linearization
    (hreg : ∀ a < L, ∀ x, AnalyticAt ℝ (Function.uncurry b) (a,x))
    (hsol : ∀ a < L, Extremal μ T c V H W (b a))
    (hr : Regular μ T V H W) {a : ℝ} (ha : a < L) :
    Jacobi (jacCoeff μ V H W (b a)) (variation b a) := by
  have reg (x : ℝ) : AnalyticAt ℝ (Function.uncurry b) (a,x) := hreg a ha x
  have he : deriv (variation b a) = variation (fun t => deriv (b t)) a :=
    funext fun x => (mixed (reg x)).deriv
  refine ⟨fun x => (mixed (reg x)).differentiableAt, fun x => ?_⟩
  rw [he]
  have h2 := mixed (analytic_dy (reg x))
  have hv : (fun t => deriv (deriv (b t)) x) =ᶠ[𝓝 a]
      (fun t => deriv (U μ V H W x) (x + b t x)) := by
    filter_upwards [gt_mem_nhds ha] with t ht
    exact ((hsol t ht).accel x).deriv
  have ht : AnalyticAt ℝ (U μ V H W x) (Y (b a) x) :=
    (hr.u_analytic x (Y (b a) x)).comp (f := fun t => (x,t)) (by fun_prop)
  have hb' : AnalyticAt ℝ (fun t => b t x) a :=
    (reg x).comp (f := fun t => (t,x)) (by fun_prop)
  have hchain := ht.deriv.differentiableAt.hasDerivAt.comp a
    (hb'.differentiableAt.hasDerivAt.const_add x)
  have hh : variation (fun t => deriv (deriv (b t))) a x =
      jacCoeff μ V H W (b a) x * variation b a x := hv.deriv_eq.trans hchain.deriv
  rw [hh] at h2
  exact h2

theorem Branch.linearization (hb : Branch μ T c V H W (Iio L) b)
    (hr : Regular μ T V H W) {a : ℝ} (ha : a < L) :
    Jacobi (jacCoeff μ V H W (b a)) (variation b a) :=
  family_linearization (b := b) hb.reg hb.solves hr ha

theorem analytic_variation {x y : ℝ} (hb : AnalyticAt ℝ (Function.uncurry b) (x,y)) :
    AnalyticAt ℝ (Function.uncurry (variation b)) (x,y) := by
  let e := ContinuousLinearMap.apply ℝ ℝ ((1,0) : ℝ × ℝ)
  refine ((e.analyticAt _).comp hb.fderiv).congr ?_
  filter_upwards [hb.eventually_analyticAt] with p hp
  exact (da_eq (x := p.1) (y := p.2) hp).symm

end PrimePeriod.Rigidity
