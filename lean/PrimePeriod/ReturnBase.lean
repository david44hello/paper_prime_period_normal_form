-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import PrimePeriod.Flow
public import PrimePeriod.RigidityShooting

@[expose] public section
noncomputable section
namespace PrimePeriod.Rigidity
open Set Filter Real PrimePeriod.Crossing
open scoped Topology

namespace ReturnIVP

abbrev Data := ℝ × ℝ
abbrev State := Data × (ℝ × ℝ)

variable {μ T c : ℝ} {V H W v : ℝ → ℝ}

def field (μ : ℝ) (V H W : ℝ → ℝ) (s : State) : State :=
  ((s.1.2, accelAt μ V H W (s.2.1,s.1.1)),
    1, straight μ V H W s.2.1 (s.2.1+s.1.1) (1+s.1.2))

def start (z : Data) : State := (z,0,0)

def cost (μ : ℝ) (V H W v : ℝ → ℝ) (x : ℝ) :=
  straight μ V H W x (Y v x) (deriv (Y v) x)

def lift (μ : ℝ) (V H W v : ℝ → ℝ) (x : ℝ) : State :=
  ((v x, deriv v x), x, ∫ t in (0:ℝ)..x, cost μ V H W v t)

attribute [local fun_prop] analyticAt_fst analyticAt_snd

theorem analytic_field (hr : Regular μ T V H W) (s : State) :
    AnalyticAt ℝ (field μ V H W) s := by
  have hu := hr.u_analytic s.2.1 (s.2.1+s.1.1)
  let g := fun t : State => (t.2.1, t.2.1+t.1.1)
  have he : AnalyticAt ℝ g s := by unfold g; fun_prop
  have hp : AnalyticAt ℝ (fun t : State => (1+t.1.2)^2 / (2:ℝ)) s := by fun_prop
  have hv : AnalyticAt ℝ (fun t : State => t.1.2) s := by fun_prop
  exact (hv.prod ((analytic_dy hu).comp (f := g) he)).prod
    (analyticAt_const.prod (hp.add (hu.comp (f := g) he)))

theorem lift_zero :
    lift μ V H W v 0 = start (v 0,deriv v 0) := by simp [lift, start]

theorem lift_ode (hr : Regular μ T V H W) (hv : Extremal μ T c V H W v) (x : ℝ) :
    HasDerivAt (lift μ V H W v) (field μ V H W (lift μ V H W v x)) x := by
  have hd := hv.smooth.differentiable (by norm_num)
  have hy : deriv (Y v) = fun t => 1 + deriv v t :=
    funext fun t => ((hasDerivAt_id' t).fun_add (hd t).hasDerivAt).deriv
  have cy : Continuous (Y v) := continuous_id'.add hd.continuous
  have cdy : Continuous (deriv (Y v)) :=
    continuous_iff_continuousAt.mpr fun t => (hv.equation t).continuousAt
  have cu : Continuous (Function.uncurry (U μ V H W)) :=
    continuous_iff_continuousAt.mpr fun p => (hr.u_analytic p.1 p.2).continuousAt
  have hc : Continuous (cost μ V H W v) :=
    ((cdy.pow 2).div_const _).add (cu.comp (continuous_id'.prodMk cy))
  have hi := intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable 0 x)
    (hc.stronglyMeasurableAtFilter _ _) hc.continuousAt
  rw [show cost μ V H W v x = straight μ V H W x (Y v x) (1+deriv v x) by
    rw [cost,hy]] at hi
  exact ((hd x).hasDerivAt.prodMk (hv.accel x)).prodMk ((hasDerivAt_id' x).prodMk hi)

end ReturnIVP
end PrimePeriod.Rigidity
