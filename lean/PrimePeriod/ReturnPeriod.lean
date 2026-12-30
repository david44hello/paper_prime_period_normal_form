-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import PrimePeriod.ReturnTangent

@[expose] public section
noncomputable section
namespace PrimePeriod.Rigidity
open Set Filter Real PrimePeriod.Crossing
open scoped Topology

namespace ReturnIVP
open scoped Interval
attribute [local fun_prop] analyticAt_fst analyticAt_snd
variable {μ T c : ℝ} {V H W v : ℝ → ℝ} {z₀ z : Data} {x : ℝ}

/-- Drop the action before comparing the state at times separated by a period. -/
def phase (μ : ℝ) (V H W : ℝ → ℝ) (q : ℝ × Data) : ℝ × Data :=
  (1,q.2.2,accelAt μ V H W (q.1,q.2.1))

theorem analytic_phase (hr : Regular μ T V H W) (q : ℝ × Data) :
    AnalyticAt ℝ (phase μ V H W) q := by
  have ha := (analytic_field hr (q.2,q.1,0)).comp
    (f := fun p : ℝ × Data => (p.2,p.1,(0:ℝ))) (x := q) (by fun_prop)
  exact analyticAt_const.prod (analyticAt_fst.comp ha)

namespace Box
variable (B : Box μ V H W z₀)

theorem overlap (h : FlowPrinciple) (hr : Regular μ T V H W)
    (hb : Icc 0 (T+T) ⊆ B.I) (hz : z ∈ B.D) (hp : B.shift T z = 0)
    (hq : B.mismatch T z = 0) (hx : x ∈ Icc 0 T) :
    B.pos z (x+T) = B.pos z x := by
  let f := fun t => (t,B.pos z t,B.vel z t)
  let g := fun t => (t,B.pos z (t+T),B.vel z (t+T))
  have hT := hr.period
  have hd (t : ℝ) (ht : t ∈ Icc 0 T) :
      HasDerivAt f (phase μ V H W (f t)) t := by
    have hm := hb (show t ∈ Icc 0 (T+T) from ⟨ht.1,by linarith [ht.2]⟩)
    exact (hasDerivAt_id' t).prodMk ((B.dpos hz hm).prodMk (B.dvel hz hm))
  have he (t : ℝ) (ht : t ∈ Icc 0 T) :
      HasDerivAt g (phase μ V H W (g t)) t := by
    have hm := hb (show t+T ∈ Icc 0 (T+T) from ⟨add_nonneg ht.1 hT.le,
      add_le_add_left ht.2 T⟩)
    have h₁ := (B.dpos hz hm).comp_add_const t T
    have h₂ := (B.dvel hz hm).comp_add_const t T
    rw [(hr.shift t (B.pos z (t+T))).1] at h₂
    exact (hasDerivAt_id' t).prodMk (h₁.prodMk h₂)
  have h₀ : g 0 = f 0 := by
    have h₁ : B.pos z T = z.1 := sub_eq_zero.mp hp
    have h₂ : B.vel z T = z.2 := sub_eq_zero.mp hq
    simp only [g,f,zero_add,h₁,h₂]
    simp only [pos,vel,B.init _ hz,start]
  have hu := unique h (analytic_phase hr) (convex_Icc 0 T) ⟨le_rfl,hT.le⟩ he hd h₀
  exact congrArg (fun q : ℝ × Data => q.2.1) (hu hx)

/-- Periodize the position. Only for closed data is this used as a solution. -/
def curve (hT : 0 < T) (z : Data) (t : ℝ) := B.pos z (toIcoMod hT 0 t)

theorem periodic (hT : 0 < T) (z : Data) : Function.Periodic (B.curve hT z) T :=
  fun t => congrArg (B.pos z) (toIcoMod_periodic hT 0 t)

theorem first (hT : 0 < T) (z : Data) (hx : x ∈ Ico 0 T) : B.curve hT z x = B.pos z x :=
  congrArg (B.pos z) ((toIcoMod_eq_self hT).mpr (by rwa [zero_add]))

theorem two_periods (h : FlowPrinciple) (hr : Regular μ T V H W)
    (hb : Icc 0 (T+T) ⊆ B.I) (hz : z ∈ B.D) (hp : B.shift T z = 0)
    (hq : B.mismatch T z = 0) (hx : x ∈ Ico 0 (T+T)) :
    B.curve hr.period z x = B.pos z x := by
  rcases lt_or_ge x T with hx'|hx'
  · exact B.first hr.period z ⟨hx.1,hx'⟩
  have hy : x-T ∈ Ico 0 T := ⟨sub_nonneg.mpr hx',by linarith [hx.2]⟩
  have he := B.overlap h hr hb hz hp hq (Ico_subset_Icc_self hy)
  have hf := B.periodic hr.period z (x-T)
  rw [sub_add_cancel] at he hf
  exact hf.trans ((B.first hr.period z hy).trans he.symm)

theorem representative (h : FlowPrinciple) (hr : Regular μ T V H W)
    (hb : Icc 0 (T+T) ⊆ B.I) (hz : z ∈ B.D) {n : ℤ}
    (hn : x+n • T ∈ Ioo 0 (T+T)) :
    ∀ᶠ y in 𝓝 (z,x), B.shift T y.1 = 0 → B.mismatch T y.1 = 0 →
      B.pos y.1 (y.2+n • T) = B.curve hr.period y.1 y.2 := by
  have hc : Continuous (fun y : Data × ℝ => y.2+n • T) := by fun_prop
  filter_upwards [continuousAt_fst.preimage_mem_nhds (B.opened.mem_nhds hz),
    hc.continuousAt.preimage_mem_nhds (isOpen_Ioo.mem_nhds hn)] with y hy ht
  intro hp hq
  exact (B.two_periods h hr hb hy hp hq (Ioo_subset_Ico_self ht)).symm.trans
    ((B.periodic hr.period y.1).zsmul n y.2)

theorem translate (hT : 0 < T) (x : ℝ) : ∃ n : ℤ, x+n • T ∈ Ioo 0 (T+T) := by
  obtain ⟨n,hn,_⟩ := existsUnique_add_zsmul_mem_Ico hT x T
  exact ⟨n,hT.trans_le hn.1,hn.2⟩

theorem flow (h : FlowPrinciple) (hr : Regular μ T V H W)
    (hb : Icc 0 (T+T) ⊆ B.I) (hz : z ∈ B.D) (x : ℝ) :
    ∃ f : Data × ℝ → ℝ, AnalyticAt ℝ f (z,x) ∧
      ∀ᶠ y in 𝓝 (z,x), B.shift T y.1 = 0 → B.mismatch T y.1 = 0 →
        f y = B.curve hr.period y.1 y.2 := by
  obtain ⟨n,hn⟩ := translate hr.period x
  refine ⟨fun y => B.pos y.1 (y.2+n • T),?_,B.representative h hr hb hz hn⟩
  exact (B.pos_analytic hz (hb (Ioo_subset_Icc_self hn))).comp
    (f := fun y : Data × ℝ => (y.1,y.2+n • T)) (x := (z,x)) (by fun_prop)

end Box
end ReturnIVP
end PrimePeriod.Rigidity
