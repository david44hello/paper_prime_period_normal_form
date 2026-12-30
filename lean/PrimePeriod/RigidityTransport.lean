-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Mathlib
public import PrimePeriod.RigidityShooting

@[expose] public section
noncomputable section
namespace PrimePeriod.Rigidity

open Filter Set Real PrimePeriod.Crossing intervalIntegral

/-- The data A,C,B in this section have already been reflected if necessary.
The signed exponential is w = σ exp(μ(X-x)). -/
structure Change (μ T a σ : ℝ) (A C B f F V H W : ℝ → ℝ) : Prop where
  pos : 0 < a
  hA : ∀ x, 0 < A x
  dA : Differentiable ℝ A
  dC : Differentiable ℝ C
  dB : Differentiable ℝ B
  pA : Function.Periodic A T
  pF : Function.Periodic F T
  df : ∀ x, HasDerivAt f (√(A x)/a) x
  dF : ∀ x, HasDerivAt F (A x*C x - μ*F x) x
  reg : Regular μ T V H W
  potential : ∀ x y, a^2 * U μ V H W x (f y) =
    A y / 2 + σ*exp (μ*(y-x))*deriv F y +
    (σ*exp (μ*(y-x)))^2 * (A y*C y^2 - B y) / 2

/-- Original stationarity, before the coordinate change. X is the lifted
position, P the physical momentum, and w the signed amplitude. -/
structure Physical (μ T σ : ℝ) (A C B X w P : ℝ → ℝ) : Prop where
  smooth : ContDiff ℝ 1 X
  turn : ∀ x, X (x+T) = X x + T
  amp : ∀ x, w x = σ * exp (μ*(X x-x))
  mom : ∀ x, P x = A (X x) * (deriv X x - 1 - w x*C (X x))
  ode : ∀ x, HasDerivAt P
    (deriv A (X x)/2 * (deriv X x - 1 - w x*C (X x))^2 -
      w x * (deriv C (X x)+μ*C (X x))*P x -
      (w x)^2 * (deriv B (X x)+2*μ*B (X x))/2) x
  zero : (∫ x in (0:ℝ)..T, (A (X x) * (deriv X x - 1 - w x*C (X x))^2 -
     (w x)^2*B (X x))/2) = 0

variable {μ T a σ : ℝ} {A C B f F V H W X w P v : ℝ → ℝ}

theorem Physical.dw (h : Physical μ T σ A C B X w P) (x : ℝ) :
    HasDerivAt w (w x * (μ*(deriv X x - 1))) x := by
  have hd := (((((h.smooth.differentiable one_ne_zero x).hasDerivAt).fun_sub
    (hasDerivAt_id' x)).const_mul μ).exp).const_mul σ
  rw [h.amp, mul_assoc]
  exact hd.congr_of_eventuallyEq (Eventually.of_forall h.amp)

/-- Differentiate the pulled-back potential in the spatial variable.
F'' + μ F' cancels against (AC)'. -/
theorem Change.potential_deriv (h : Change μ T a σ A C B f F V H W) (x y : ℝ) :
    let r := σ * exp (μ*(y-x))
    a * √(A y) * deriv (U μ V H W x) (f y) =
      deriv A y / 2 + r * (deriv A y*C y + A y*deriv C y) +
      r^2/2 * (deriv A y * C y^2 + 2*A y*C y*deriv C y - deriv B y +
        2*μ*(A y*C y^2-B y)) := by
  have hu : AnalyticAt ℝ (U μ V H W x) (f y) :=
    (h.reg.u_analytic x (f y)).comp (f := fun t => (x,t)) (by fun_prop)
  have dl := (hu.differentiableAt.hasDerivAt.comp y (h.df y)).const_mul (a^2)
  have da := (h.dA y).hasDerivAt
  have dc := (h.dC y).hasDerivAt
  have db := (h.dB y).hasDerivAt
  have dr := ((((hasDerivAt_id' y).sub_const x).const_mul μ).exp).const_mul σ
  have d2 := (da.fun_mul dc).fun_sub ((h.dF y).const_mul μ)
  have d2' : HasDerivAt (deriv F) (deriv A y * C y + A y * deriv C y - μ * deriv F y) y := by
    rw [(h.dF y).deriv]
    exact d2.congr_of_eventuallyEq (Eventually.of_forall fun t => (h.dF t).deriv)
  have ds := ((da.fun_mul (dc.pow 2)).fun_sub db)
  have dh := (((da.div_const 2).fun_add (dr.fun_mul d2')).fun_add
    (((dr.pow 2).fun_mul ds).div_const 2))
  have hdl := dl.congr_of_eventuallyEq
    (show (fun t => A t / 2 + σ*exp (μ*(t-x))*deriv F t +
      (σ*exp (μ*(t-x)))^2 * (A t*C t^2 - B t) / 2) =ᶠ[nhds y]
      (fun t => a^2 * ((U μ V H W x ∘ f) t)) from Eventually.of_forall fun t =>
        (h.potential x t).symm)
  have he := hdl.unique dh
  have hp := h.pos.ne'
  rw [show a^2 * (deriv (U μ V H W x) (f y) * (√(A y)/a)) =
    a * √(A y) * deriv (U μ V H W x) (f y) by field_simp] at he
  simp only [Pi.pow_apply] at he
  dsimp only
  rw [he]
  ring

theorem Change.momentum (h : Change μ T a σ A C B f F V H W)
    (p : Physical μ T σ A C B X w P) (hy : ∀ x, Y v x = f (X x)) (x : ℝ) :
    a * deriv (Y v) x = √(A (X x)) * deriv X x := by
  have he : Y v = f ∘ X := funext hy
  rw [he,((h.df (X x)).comp x (p.smooth.differentiable one_ne_zero x).hasDerivAt).deriv]
  have hp := h.pos.ne'
  field_simp

/-- The transformed trajectory satisfies Y'' = U_Y. Differentiate
a√A Y' = P + A + wAC and use the original momentum equation. -/
theorem Change.equation (h : Change μ T a σ A C B f F V H W)
    (p : Physical μ T σ A C B X w P) (hy : ∀ x, Y v x = f (X x))
    (hs : ContDiff ℝ 2 v) (x : ℝ) :
    HasDerivAt (deriv (Y v)) (deriv (U μ V H W x) (Y v x)) x := by
  have hy2 : ContDiff ℝ 2 (Y v) := contDiff_id.add hs
  have hp2 : DifferentiableAt ℝ (deriv (Y v)) x :=
    (show ContDiff ℝ (1+1) (Y v) by norm_num; exact hy2).deriv'.differentiable one_ne_zero x
  have dx := (p.smooth.differentiable one_ne_zero x).hasDerivAt
  have da := (h.dA (X x)).hasDerivAt.comp x dx
  have dc := (h.dC (X x)).hasDerivAt.comp x dx
  have dm := da.sqrt (h.hA (X x)).ne'
  have dl := (dm.fun_mul hp2.hasDerivAt).const_mul a
  have dr := ((p.ode x).fun_add da).fun_add ((p.dw x).fun_mul (da.fun_mul dc))
  have he (t : ℝ) : a * (√(A (X t)) * deriv (Y v) t) =
      P t + A (X t) + w t * (A (X t)*C (X t)) := by
    rw [mul_left_comm,h.momentum p hy t,← mul_assoc,← sq,Real.sq_sqrt (h.hA _).le,p.mom t]
    ring
  have hdl := dl.congr_of_eventuallyEq
    (show (fun t => P t + A (X t) + w t * (A (X t)*C (X t))) =ᶠ[nhds x] _ from
      Eventually.of_forall fun t => (he t).symm)
  have ht := hdl.unique dr
  simp only [Function.comp_apply] at ht
  have hp := h.momentum p hy x
  have hx := h.potential_deriv x (X x)
  simp only [← p.amp x] at hx
  have hn := sqrt_pos.mpr (h.hA (X x))
  have hr : a * (deriv A (X x) * deriv X x / (2*√(A (X x))) * deriv (Y v) x) =
      deriv A (X x) / 2 * (deriv X x)^2 := by
    rw [mul_left_comm,hp]
    field_simp
  rw [mul_add, hr, p.mom x] at ht
  rw [hy x]
  apply HasDerivAt.congr_deriv hp2.hasDerivAt
  apply mul_left_cancel₀ (mul_pos h.pos hn).ne'
  linear_combination ht - hx


/-- Original negative action density in lifted variables. -/
def physicalCost (A C B X w : ℝ → ℝ) (t : ℝ) :=
  (A (X t) * (deriv X t - 1 - w t*C (X t))^2 - w t ^ 2 * B (X t))/2

theorem Change.value (h : Change μ T a σ A C B f F V H W)
    (p : Physical μ T σ A C B X w P) (hy : ∀ x, Y v x = f (X x)) :
    (∫ x in (0:ℝ)..T, straight μ V H W x (Y v x) (deriv (Y v) x)) =
      (∫ x in (0:ℝ)..T, A x) / a^2 := by
  let G := fun t => w t * F (X t)
  let d := fun t => w t * (μ*(deriv X t - 1)) * F (X t) +
    w t * ((A (X t)*C (X t) - μ*F (X t)) * deriv X t)
  have hg (t : ℝ) : HasDerivAt G (d t) t :=
    (p.dw t).fun_mul ((h.dF (X t)).comp t (p.smooth.differentiable one_ne_zero t).hasDerivAt)
  have hgp : G T = G 0 := by
    have ht : X T = X 0 + T := by simpa using p.turn 0
    simp only [G,p.amp,ht,h.pF _,add_sub_cancel_right,sub_zero]
  have he (t : ℝ) :
      a^2 * straight μ V H W t (Y v t) (deriv (Y v) t) =
        (A ∘ X) t * deriv X t + d t + physicalCost A C B X w t := by
    have hv := h.potential t (X t)
    rw [← p.amp t,(h.dF (X t)).deriv,← hy t] at hv
    have hh := congrArg (fun r : ℝ => r^2) (h.momentum p hy t)
    simp only [mul_pow,sq_sqrt (h.hA (X t)).le] at hh
    simp only [straight,physicalCost,Function.comp_apply,d]
    linear_combination hv + hh/2
  have hcX := p.smooth.continuous
  have hdX := p.smooth.continuous_deriv le_rfl
  have hcF : Continuous F := continuous_iff_continuousAt.mpr fun x => (h.dF x).continuousAt
  have hcw : Continuous w := continuous_iff_continuousAt.mpr fun x => (p.dw x).continuousAt
  have hca := h.dA.continuous
  have hcc := h.dC.continuous
  have hcb := h.dB.continuous
  have hc : Continuous d := by unfold d; fun_prop
  have hco : Continuous (physicalCost A C B X w) := by unfold physicalCost; fun_prop
  have hi : Continuous (fun t => (A ∘ X) t * deriv X t) := (hca.comp hcX).mul hdX
  have hd := integral_eq_sub_of_hasDerivAt (a := (0:ℝ)) (b := T)
    (fun t _ => hg t) (hc.intervalIntegrable _ _)
  rw [hgp,sub_self] at hd
  have hx := integral_comp_mul_deriv (a := (0:ℝ)) (b := T)
    (fun t _ => (p.smooth.differentiable one_ne_zero t).hasDerivAt) hdX.continuousOn hca
  rw [show X T = X 0 + T by simpa using p.turn 0,
    h.pA.intervalIntegral_add_eq (X 0) 0,zero_add] at hx
  have hz : (∫ t in (0:ℝ)..T, physicalCost A C B X w t) = 0 := p.zero
  rw [eq_div_iff (pow_ne_zero 2 h.pos.ne'),mul_comm,← integral_const_mul]
  simp_rw [he]
  rw [integral_add ((hi.intervalIntegrable _ _).add (hc.intervalIntegrable _ _))
    (hco.intervalIntegrable _ _),integral_add (hi.intervalIntegrable _ _) (hc.intervalIntegrable _ _),
    hz,hd,hx,add_zero,add_zero]

theorem Change.extremal (h : Change μ T a σ A C B f F V H W)
    (p : Physical μ T σ A C B X w P) (hy : ∀ x, Y v x = f (X x))
    (hl : Loop T v) (hs : ContDiff ℝ 2 v) :
    Extremal μ T ((∫ x in (0:ℝ)..T, A x) / a^2) V H W v :=
  ⟨hl,hs,h.equation p hy hs,h.value p hy⟩


/-- Original small solutions indexed by their straightened initial point.
The position is still X, and stationarity and action are in the physical
variables. No differential equation or cost for Y is assumed. -/
structure Lift (μ T σ : ℝ) (A C B f : ℝ → ℝ) where
  L : ℝ
  X : ℝ → ℝ → ℝ
  analytic : ∀ a < L, ∀ x, AnalyticAt ℝ (Function.uncurry X) (a,x)
  start : ∀ a < L, f (X a 0) = a
  positive : ∀ a < L, ∀ x, 0 < variation X a x
  low : ∀ z : ℝ, ∀ᶠ a in atBot, ∀ x, X a x - x ≤ z
  solves : ∀ a < L, ∃ w P, Physical μ T σ A C B (X a) w P

theorem analytic_loop (hT : 0 < T) (hp : Function.Periodic v T)
    (hs : ContDiff ℝ 2 v) : Loop T v := by
  have hd := hs.differentiable (by norm_num)
  have hd' : Function.Periodic (deriv v) T := by
    intro x
    rw [← deriv_comp_add_const,funext hp]
  obtain ⟨x,hx⟩ := periodic_max hT (f := fun t => |deriv v t|)
    (fun t => by simp only [hd' t]) (hs.continuous_deriv (by norm_num)).abs
  refine ⟨hp,⟨|deriv v x|,abs_nonneg _⟩,lipschitzWith_of_nnNorm_deriv_le hd (fun t => ?_)⟩
  change ‖deriv v t‖ ≤ |deriv v x|
  rw [Real.norm_eq_abs]
  exact hx t

theorem Change.small (h : Change μ T a σ A C B f F V H W)
    (hf : ∀ x, AnalyticAt ℝ f x) (ht : ∀ x, f (x+T) = f x + T)
    (s : Lift μ T σ A C B f) :
    Small μ T ((∫ t in (0:ℝ)..T, A t) / a^2) V H W := by
  let b := fun t x => f (s.X t x) - x
  have hr (t : ℝ) (ht' : t < s.L) (x : ℝ) :
      AnalyticAt ℝ (Function.uncurry b) (t,x) :=
    ((hf _).comp (s.analytic t ht' x)).sub analyticAt_snd
  refine ⟨s.L,b,IsLowerSet.Iio _,isOpen_Iio,hr,?_,?_,?_,?_⟩
  · intro t htl
    simp [b,s.start t htl]
  · intro t htl x
    have hc : AnalyticAt ℝ (fun u => s.X u x) t :=
      (s.analytic t htl x).comp (f := fun u => (u,x)) (by fun_prop)
    have hd := ((h.df (s.X t x)).comp t hc.differentiableAt.hasDerivAt).sub_const x
    change 0 < deriv (fun u => (f ∘ (fun r => s.X r x)) u - x) t
    rw [hd.deriv]
    exact mul_pos (div_pos (Real.sqrt_pos.mpr (h.hA _)) h.pos) (s.positive t htl x)
  · intro z
    have hp : Function.Periodic (fun x => f x - x) T := fun x => by
      simp only [ht x,add_sub_add_right_eq_sub]
    obtain ⟨x,hx⟩ := periodic_max h.reg.period hp
      ((continuous_iff_continuousAt.mpr fun x => (hf x).continuousAt).sub continuous_id')
    filter_upwards [eventually_lt_atBot s.L,s.low (z-(f x-x))] with t htl htx
    exact ⟨htl,fun y => by unfold b; linarith [htx y,hx (s.X t y)]⟩
  · intro t htl
    obtain ⟨w,P,hp⟩ := s.solves t htl
    have hb : ContDiff ℝ 2 (b t) := by
      rw [contDiff_iff_contDiffAt]
      intro x
      have ha : AnalyticAt ℝ (b t) x :=
        (hr t htl x).comp (f := fun u => (t,u)) (by fun_prop)
      exact ha.contDiffAt
    have hper : Function.Periodic (b t) T := fun x => by
      simp only [b,hp.turn x,ht _,add_sub_add_right_eq_sub]
    exact h.extremal hp (fun x => by simp [Y,b]) (analytic_loop h.reg.period hper hb) hb

end PrimePeriod.Rigidity
