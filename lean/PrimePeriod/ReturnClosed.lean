-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import PrimePeriod.ReturnPeriod
public import PrimePeriod.RigidityTransport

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

theorem test (h : FlowPrinciple) (hr : Regular μ T V H W) (hb : Icc 0 (T+T) ⊆ B.I)
    (w : ℝ → ℝ) (c : ℝ) (hw : Extremal μ T c V H W w)
    (z : Data) (hz : z ∈ B.D) (he : z = (w 0,deriv w 0)) :
    B.shift T z = 0 ∧ B.mismatch T z = 0 ∧ B.integral T z = c ∧ B.curve hr.period z = w := by
  subst z
  have hm := B.matches_lift h hr hw hz
  have ht := hr.period
  have hT := hm (hb (show T ∈ Icc 0 (T+T) from ⟨ht.le,le_add_of_nonneg_right ht.le⟩))
  have hper : Function.Periodic (deriv w) T := by
    intro t
    rw [← deriv_comp_add_const,funext hw.loop.1]
  have hwT : w T = w 0 := by simpa using hw.loop.1 0
  have hdT : deriv w T = deriv w 0 := by simpa using hper 0
  refine ⟨?_,?_,?_,?_⟩
  · simp only [shift,pos,hT,lift,hwT,sub_self]
  · simp only [mismatch,vel,hT,lift,hdT,sub_self]
  · rw [integral,act,hT]
    exact hw.value
  · funext t
    obtain ⟨n,hn,_⟩ := existsUnique_add_zsmul_mem_Ico ht t 0
    rw [zero_add] at hn
    have hi : t+n • T ∈ B.I := hb ⟨hn.1,by linarith [hn.2]⟩
    rw [← (B.periodic hr.period _).zsmul n t,B.first hr.period _ hn,pos,hm hi]
    exact hw.loop.1.zsmul n t

/-- Use a fixed time translate on a neighborhood of the point, so
differentiation never crosses a discontinuity of the residue map. -/
theorem dynamics (h : FlowPrinciple) (hr : Regular μ T V H W)
    (hb : Icc 0 (T+T) ⊆ B.I) (hz : z ∈ B.D) (hp : B.shift T z = 0)
    (hq : B.mismatch T z = 0) {n : ℤ} (hn : x+n • T ∈ Ioo 0 (T+T)) :
    HasDerivAt (B.curve hr.period z) (B.vel z (x+n • T)) x ∧
    HasDerivAt (deriv (B.curve hr.period z))
      (accelAt μ V H W (x,B.curve hr.period z x)) x := by
  have he : B.curve hr.period z =ᶠ[𝓝 x] (fun t => B.pos z (t+n • T)) := by
    have hc : Tendsto (fun t => (z,t)) (𝓝 x) (𝓝 (z,x)) :=
      tendsto_const_nhds.prodMk_nhds tendsto_id
    filter_upwards [hc.eventually (B.representative h hr hb hz hn)] with t ht
    exact (ht hp hq).symm
  have hi := hb (Ioo_subset_Icc_self hn)
  refine ⟨((B.dpos hz hi).comp_add_const x (n • T)).congr_of_eventuallyEq he,?_⟩
  have hd : deriv (B.curve hr.period z) =ᶠ[𝓝 x] (fun t => B.vel z (t+n • T)) := by
    refine he.deriv.trans ?_
    have hc : Continuous (fun t : ℝ => t+n • T) := by fun_prop
    filter_upwards [hc.continuousAt.preimage_mem_nhds (B.op.mem_nhds hi)] with t ht
    exact ((B.dpos hz (show t+n • T ∈ B.I from ht)).comp_add_const t (n • T)).deriv
  have hj := (B.dvel hz hi).comp_add_const x (n • T)
  have hacc : Function.Periodic (fun t => accelAt μ V H W (t,B.curve hr.period z x)) T :=
    fun t => (hr.shift t _).1
  have hs : accelAt μ V H W (x+n • T,B.pos z (x+n • T)) =
      accelAt μ V H W (x,B.curve hr.period z x) := by
    rw [← show B.curve hr.period z x = B.pos z (x+n • T) from he.eq_of_nhds]
    exact hacc.zsmul n x
  rw [hs] at hj
  exact hj.congr_of_eventuallyEq hd

theorem smooth (h : FlowPrinciple) (hr : Regular μ T V H W)
    (hb : Icc 0 (T+T) ⊆ B.I) (hz : z ∈ B.D) (hp : B.shift T z = 0)
    (hq : B.mismatch T z = 0) : ContDiff ℝ 2 (B.curve hr.period z) := by
  apply contDiff_iff_contDiffAt.mpr
  intro t
  obtain ⟨f,ha,hf⟩ := B.flow h hr hb hz t
  have ha' : AnalyticAt ℝ (fun s => f (z,s)) t :=
    ha.comp (f := fun s => (z,s)) (by fun_prop)
  have hc : Tendsto (fun s => (z,s)) (𝓝 t) (𝓝 (z,t)) :=
    tendsto_const_nhds.prodMk_nhds tendsto_id
  have han : AnalyticAt ℝ (B.curve hr.period z) t := by
    apply ha'.congr
    filter_upwards [hc.eventually hf] with s hs
    exact hs hp hq
  exact han.contDiffAt

theorem solve (h : FlowPrinciple) (hr : Regular μ T V H W)
    (hb : Icc 0 (T+T) ⊆ B.I) (hz : z ∈ B.D) (hp : B.shift T z = 0)
    (hq : B.mismatch T z = 0) :
    B.curve hr.period z 0 = z.1 ∧
    Extremal μ T (B.integral T z) V H W (B.curve hr.period z) := by
  let w := B.curve hr.period z
  have hw₀ : w 0 = z.1 := by
    dsimp only [w]
    rw [B.first hr.period z ⟨le_rfl,hr.period⟩,pos,B.init _ hz]
    rfl
  have ht := hr.period
  have hn : (0:ℝ)+(1:ℤ) • T ∈ Ioo 0 (T+T) := by
    simpa using (show T ∈ Ioo 0 (T+T) from ⟨ht,by linarith⟩)
  have hd₀ : deriv w 0 = z.2 := by
    have h₁ := (B.dynamics h hr hb hz hp hq hn).1.deriv
    rw [one_smul,zero_add] at h₁
    exact h₁.trans (sub_eq_zero.mp hq)
  have hw : ContDiff ℝ 2 w := B.smooth h hr hb hz hp hq
  have hy : deriv (Y w) = fun t => 1 + deriv w t :=
    funext fun t => ((hasDerivAt_id' t).fun_add
      (hw.differentiable (by norm_num) t).hasDerivAt).deriv
  let C := ∫ t in (0:ℝ)..T, cost μ V H W w t
  have he : Extremal μ T C V H W w := by
    refine ⟨analytic_loop ht (B.periodic ht z) hw,hw,?_,rfl⟩
    intro t
    rw [hy]
    obtain ⟨n,hn'⟩ := translate ht t
    exact (B.dynamics h hr hb hz hp hq hn').2.const_add 1
  have hi : B.integral T z = C :=
    (B.test h hr hb w C he z hz (Prod.ext hw₀.symm hd₀.symm)).2.2.1
  rw [hi]
  exact ⟨hw₀,he⟩

end Box
end ReturnIVP
end PrimePeriod.Rigidity
