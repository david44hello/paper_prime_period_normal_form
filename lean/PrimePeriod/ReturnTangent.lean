-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import PrimePeriod.ReturnBox

@[expose] public section
noncomputable section
namespace PrimePeriod.Rigidity
open Set Filter Real PrimePeriod.Crossing
open scoped Topology

namespace ReturnIVP
open scoped Interval
attribute [local fun_prop] analyticAt_fst analyticAt_snd
variable {μ T c : ℝ} {V H W v : ℝ → ℝ} {z₀ z : Data} {x : ℝ}

namespace Box
variable (B : Box μ V H W z₀)

theorem pos_analytic (hz : z ∈ B.D) (hx : x ∈ B.I) :
    AnalyticAt ℝ (Function.uncurry B.pos) (z,x) :=
  analyticAt_fst.comp (analyticAt_fst.comp (B.ana _ hz _ hx))

theorem vel_analytic (hz : z ∈ B.D) (hx : x ∈ B.I) :
    AnalyticAt ℝ (Function.uncurry B.vel) (z,x) :=
  analyticAt_snd.comp (analyticAt_fst.comp (B.ana _ hz _ hx))

theorem act_analytic (hz : z ∈ B.D) (hx : x ∈ B.I) :
    AnalyticAt ℝ (Function.uncurry B.act) (z,x) :=
  analyticAt_snd.comp (analyticAt_snd.comp (B.ana _ hz _ hx))

def shift (T : ℝ) (z : Data) := B.pos z T - z.1
def mismatch (T : ℝ) (z : Data) := B.vel z T - z.2
def integral (T : ℝ) (z : Data) := B.act z T

theorem shift_analytic (ht : T ∈ B.I) : AnalyticOnNhd ℝ (B.shift T) B.D :=
  fun z hz => ((B.pos_analytic hz ht).comp (f := fun q => (q,T)) (by fun_prop)).sub
    analyticAt_fst

theorem mismatch_analytic (ht : T ∈ B.I) : AnalyticOnNhd ℝ (B.mismatch T) B.D :=
  fun z hz => ((B.vel_analytic hz ht).comp (f := fun q => (q,T)) (by fun_prop)).sub
    analyticAt_snd

theorem integral_analytic (ht : T ∈ B.I) : AnalyticOnNhd ℝ (B.integral T) B.D :=
  fun z hz => (B.act_analytic hz ht).comp (f := fun q => (q,T)) (by fun_prop)

def b (p : ℝ) := B.pos (z₀.1,p)
def d (p : ℝ) := B.vel (z₀.1,p)
def j := variation B.b z₀.2
def jp := variation B.d z₀.2

theorem nearby : ∀ᶠ p in 𝓝 z₀.2, (z₀.1,p) ∈ B.D :=
  (continuous_const.prodMk continuous_id').continuousAt.eventually (B.opened.eventually_mem B.base)

theorem j_zero : B.j 0 = 0 := by
  have he : (fun p => B.b p 0) =ᶠ[𝓝 z₀.2] fun _ => z₀.1 := by
    filter_upwards [B.nearby] with p hp
    simp [b,pos,B.init _ hp,start]
  exact he.deriv_eq.trans (hasDerivAt_const _ _).deriv

theorem jp_zero : B.jp 0 = 1 := by
  have he : (fun p => B.d p 0) =ᶠ[𝓝 z₀.2] fun p => p := by
    filter_upwards [B.nearby] with p hp
    simp [d,vel,B.init _ hp,start]
  exact he.deriv_eq.trans (hasDerivAt_id' _).deriv

theorem j_deriv (hx : x ∈ B.I) : HasDerivAt B.j (B.jp x) x := by
  have h₁ : AnalyticAt ℝ (fun q : ℝ × ℝ => ((z₀.1,q.1),q.2)) (z₀.2,x) := by fun_prop
  have h₂ := (B.pos_analytic B.base hx).comp (f := fun q : ℝ × ℝ => ((z₀.1,q.1),q.2)) h₁
  have ha : AnalyticAt ℝ (Function.uncurry B.b) (z₀.2,x) := h₂
  have he : (fun p => deriv (B.b p) x) =ᶠ[𝓝 z₀.2] (fun p => B.d p x) := by
    filter_upwards [B.nearby] with p hp
    exact (B.dpos hp hx).deriv
  have hd := mixed ha
  rw [show variation (fun p => deriv (B.b p)) z₀.2 x = B.jp x from he.deriv_eq] at hd
  exact hd

theorem jp_deriv (hr : Regular μ T V H W) (hx : x ∈ B.I) :
    HasDerivAt B.jp (coeffAt μ V H W (x,B.pos z₀ x) * B.j x) x := by
  have h₁ : AnalyticAt ℝ (fun q : ℝ × ℝ => ((z₀.1,q.1),q.2)) (z₀.2,x) := by fun_prop
  have h₂ := (B.vel_analytic B.base hx).comp (f := fun q : ℝ × ℝ => ((z₀.1,q.1),q.2)) h₁
  have ha : AnalyticAt ℝ (Function.uncurry B.d) (z₀.2,x) := h₂
  have he : (fun p => deriv (B.d p) x) =ᶠ[𝓝 z₀.2]
      (fun p => deriv (U μ V H W x) (x+B.b p x)) := by
    filter_upwards [B.nearby] with p hp
    exact (B.dvel hp hx).deriv
  have hu : AnalyticAt ℝ (U μ V H W x) (x+B.b z₀.2 x) :=
    (hr.u_analytic x _).comp (f := fun t => (x,t)) (by fun_prop)
  have hb : AnalyticAt ℝ (fun p => B.b p x) z₀.2 :=
    (B.pos_analytic B.base hx).comp (f := fun p => ((z₀.1,p),x)) (by fun_prop)
  have hc := hu.deriv.differentiableAt.hasDerivAt.comp z₀.2
    (hb.differentiableAt.hasDerivAt.const_add x)
  have he' : variation (fun p => deriv (B.d p)) z₀.2 x =
      coeffAt μ V H W (x,B.pos z₀ x) * B.j x := he.deriv_eq.trans hc.deriv
  have hd := mixed ha
  rw [he'] at hd
  exact hd

theorem j_agree (C : Box μ V H W z₀) (h : FlowPrinciple)
    (hr : Regular μ T V H W) (hx : x ∈ B.I) (hy : x ∈ C.I) : B.j x = C.j x := by
  have he : (fun p => B.b p x) =ᶠ[𝓝 z₀.2] (fun p => C.b p x) := by
    filter_upwards [B.nearby,C.nearby] with p hp hq
    have h₀ := (B.init _ hp).trans (C.init _ hq).symm
    have heq := unique h (analytic_field hr) (B.cv.inter C.cv) ⟨B.zero,C.zero⟩
      (fun t ht => B.ode _ hp t ht.1) (fun t ht => C.ode _ hq t ht.2) h₀
    exact congrArg (fun s : State => s.1.1) (heq (show x ∈ B.I ∩ C.I from ⟨hx,hy⟩))
  exact he.deriv_eq

theorem shift_derivative (ht : T ∈ B.I) :
    fderiv ℝ (B.shift T) z₀ (0,1) = B.j T := by
  have hd := (B.shift_analytic ht _ B.base).differentiableAt.hasFDerivAt.comp_hasDerivAt
    z₀.2 ((hasDerivAt_const z₀.2 z₀.1).prodMk (hasDerivAt_id' z₀.2))
  have ha : AnalyticAt ℝ (fun p => B.b p T) z₀.2 :=
    (B.pos_analytic B.base ht).comp (f := fun p => ((z₀.1,p),T)) (by fun_prop)
  exact hd.unique (ha.differentiableAt.hasDerivAt.sub_const z₀.1)

end Box

/-- Only the infinitesimal variation is glued. The neighborhood of initial
data for the nonlinear IVP may shrink with the time interval. -/
theorem tangent (h : FlowPrinciple) (hr : Regular μ T V H W)
    (hv : Extremal μ T c V H W v) (B : Box μ V H W (v 0,deriv v 0)) (ht : T ∈ B.I) :
    ∃ k, Jacobi (jacCoeff μ V H W v) k ∧ k 0 = 0 ∧ deriv k 0 = 1 ∧
      fderiv ℝ (B.shift T) (v 0,deriv v 0) (0,1) = k T := by
  choose C hC using exists_box h hr hv
  let k := fun t => (C t).j t
  have germ (A : Box μ V H W (v 0,deriv v 0)) {t : ℝ} (ht' : t ∈ A.I) :
      k =ᶠ[𝓝 t] A.j := by
    filter_upwards [A.op.eventually_mem ht'] with u hu
    exact (C u).j_agree A h hr (hC u) hu
  have hd (A : Box μ V H W (v 0,deriv v 0)) {t : ℝ} (ht' : t ∈ A.I) :
      HasDerivAt k (A.jp t) t :=
    (A.j_deriv ht').congr_of_eventuallyEq (germ A ht')
  refine ⟨k,⟨fun t => (hd _ (hC t)).differentiableAt,?_⟩,
    (germ B B.zero).eq_of_nhds.trans B.j_zero,(hd B B.zero).deriv.trans B.jp_zero,
    (B.shift_derivative ht).trans (germ B ht).eq_of_nhds.symm⟩
  intro t
  have he : deriv k =ᶠ[𝓝 t] (C t).jp := by
    filter_upwards [(C t).op.eventually_mem (hC t)] with u hu
    exact (hd _ hu).deriv
  have hp : (C t).pos (v 0,deriv v 0) t = v t :=
    congrArg (fun s : State => s.1.1)
      ((C t).matches_lift h hr hv (C t).base (hC t))
  have h₂ := (C t).jp_deriv hr (hC t)
  rw [hp] at h₂
  exact h₂.congr_of_eventuallyEq he

end ReturnIVP
end PrimePeriod.Rigidity
