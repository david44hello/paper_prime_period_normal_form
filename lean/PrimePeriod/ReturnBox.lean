-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import PrimePeriod.ReturnBase

@[expose] public section
noncomputable section
namespace PrimePeriod.Rigidity
open Set Filter Real PrimePeriod.Crossing
open scoped Topology

namespace ReturnIVP
open scoped Interval
attribute [local fun_prop] analyticAt_fst analyticAt_snd
variable {μ T c : ℝ} {V H W v : ℝ → ℝ} {z₀ z : Data} {x : ℝ}

/-- Rescaling by the signed endpoint handles both directions of time. -/
theorem unique (h : FlowPrinciple) {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {F : E → E} (ha : ∀ y, AnalyticAt ℝ F y)
    {u w : ℝ → E} {I : Set ℝ} (hc : Convex ℝ I) (hz : 0 ∈ I)
    (hu : ∀ t ∈ I, HasDerivAt u (F (u t)) t)
    (hw : ∀ t ∈ I, HasDerivAt w (F (w t)) t)
    (he : u 0 = w 0) : EqOn u w I := by
  intro t ht
  let a := fun s : ℝ => s*t
  let G := fun y => t • F y
  have ga (y : E) : AnalyticAt ℝ G y := analyticAt_const.smul (ha y)
  have hd (f : ℝ → E) (hf : ∀ s ∈ I, HasDerivAt f (F (f s)) s) :
      ∀ s ∈ Icc (0:ℝ) 1, HasDerivAt (f ∘ a) (G ((f ∘ a) s)) s := by
    intro s hs
    have hs' : a s ∈ I := by
      simpa [a,smul_eq_mul] using hc hz ht (sub_nonneg.mpr hs.2) hs.1 (sub_add_cancel 1 s)
    have da : HasDerivAt a t s := by simpa [a] using (hasDerivAt_id' s).mul_const t
    exact (hf _ hs').scomp s da
  obtain ⟨_,_,φ,_,hb,_,_,_,huq⟩ :=
    h E G (u ∘ a) 1 one_pos ga (hd u hu)
  have hf := huq _ hb (u ∘ a) rfl (hd u hu) 1 ⟨zero_le_one,le_rfl⟩
  have hg := huq _ hb (w ∘ a) (by simp [a,he]) (hd w hw) 1 ⟨zero_le_one,le_rfl⟩
  simpa [a] using hf.symm.trans hg

/-- The initial data and time variables range over open sets. Time zero
belongs to the interval even for a flow constructed by reversing time. -/
structure Box (μ : ℝ) (V H W : ℝ → ℝ) (z₀ : Data) where
  D : Set Data
  opened : IsOpen D
  base : z₀ ∈ D
  I : Set ℝ
  op : IsOpen I
  cv : Convex ℝ I
  zero : 0 ∈ I
  f : Data → ℝ → State
  init : ∀ z ∈ D, f z 0 = start z
  ana : ∀ z ∈ D, ∀ t ∈ I, AnalyticAt ℝ (Function.uncurry f) (z,t)
  ode : ∀ z ∈ D, ∀ t ∈ I, HasDerivAt (f z) (field μ V H W (f z t)) t

theorem exists_box (h : FlowPrinciple) (hr : Regular μ T V H W)
    (hv : Extremal μ T c V H W v) (x : ℝ) :
    ∃ B : Box μ V H W (v 0,deriv v 0), x ∈ B.I := by
  obtain ⟨σ,hσ,hx⟩ : ∃ σ : ℝ, σ*σ = 1 ∧ 0 ≤ σ*x := by
    rcases le_total 0 x with h'|h'
    · exact ⟨1,by simp,by simpa using h'⟩
    · exact ⟨-1,by norm_num,by simpa using h'⟩
  let L := σ*x + 1
  have hL : 0 < L := by unfold L; positivity
  let a : ℝ →ₗ[ℝ] ℝ := σ • LinearMap.id
  have ha : ∀ t, HasDerivAt a σ t := fun t => by
    change HasDerivAt (fun u => σ*u) σ t
    simpa using (hasDerivAt_id' t).const_mul σ
  let G := fun y => σ • field μ V H W y
  let u := lift μ V H W v
  have dg (t : ℝ) : HasDerivAt (u ∘ a) (G ((u ∘ a) t)) t :=
    (lift_ode hr hv (a t)).scomp t (ha t)
  have hg (y : State) : AnalyticAt ℝ G y :=
    (analyticAt_const (v := σ)).smul (analytic_field hr y)
  obtain ⟨D,r,φ,ho,hb,hr',hi,hf,_⟩ := h State G (u ∘ a) L hL
    hg (fun t _ => dg t)
  have hbase : start (v 0,deriv v 0) ∈ D := by
    simpa only [Function.comp_apply,map_zero,u,lift_zero] using hb
  let I := a ⁻¹' Ioo (-r) (L+r)
  have hzero : 0 ∈ I := by
    change a 0 ∈ Ioo _ _
    rw [map_zero]
    exact ⟨neg_lt_zero.mpr hr',add_pos hL hr'⟩
  have ht : x ∈ I := by
    change σ*x ∈ Ioo (-r) (L+r)
    unfold L
    constructor <;> linarith
  let f := fun z t => φ (start z) (a t)
  refine ⟨⟨start ⁻¹' D,ho.preimage (by unfold start; fun_prop),hbase,I,
    isOpen_Ioo.preimage a.continuous_of_finiteDimensional,
    (convex_Ioo _ _).linear_preimage a,hzero,f,?_,?_,?_⟩,ht⟩
  · intro z hz
    simpa only [f,map_zero] using hi _ hz
  · intro z hz t ht'
    let p := fun q : Data × ℝ => (start q.1,a q.2)
    have hp : AnalyticAt ℝ p (z,t) := by
      change AnalyticAt ℝ (fun q : Data × ℝ => ((q.1,(0:ℝ),(0:ℝ)),σ*q.2)) (z,t)
      fun_prop
    exact (hf (start z) hz (a t) ht').1.comp (f := p) hp
  · intro z hz t ht'
    have hd := (hf (start z) hz (a t) ht').2.scomp t (ha t)
    simp only [G,smul_smul,hσ,one_smul] at hd
    exact hd

theorem proj₁ {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {u : ℝ → E × F} {d : E × F}
    (hd : HasDerivAt u d x) : HasDerivAt (fun t => (u t).1) d.1 x :=
  (hasFDerivAt_fst (𝕜 := ℝ) (p := u x)).comp_hasDerivAt x hd

theorem proj₂ {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {u : ℝ → E × F} {d : E × F}
    (hd : HasDerivAt u d x) : HasDerivAt (fun t => (u t).2) d.2 x :=
  (hasFDerivAt_snd (𝕜 := ℝ) (p := u x)).comp_hasDerivAt x hd

namespace Box

variable (B : Box μ V H W z₀)

theorem clock (hz : z ∈ B.D) (hx : x ∈ B.I) : (B.f z x).2.1 = x := by
  let g := fun t => (B.f z t).2.1 - t
  have hd (t : ℝ) (ht : t ∈ B.I) : HasDerivAt g 0 t := by
    have h1 : HasDerivAt (fun u => (B.f z u).2.1) 1 t :=
      proj₁ (proj₂ (B.ode z hz t ht))
    simpa only [sub_self] using h1.fun_sub (hasDerivAt_id' t)
  have he := B.op.is_const_of_deriv_eq_zero B.cv.isPreconnected
    (fun t ht => (hd t ht).differentiableAt.differentiableWithinAt)
    (fun t ht => (hd t ht).deriv) hx B.zero
  simpa [g,B.init z hz,start,sub_eq_zero] using he

def pos (z : Data) (x : ℝ) := (B.f z x).1.1
def vel (z : Data) (x : ℝ) := (B.f z x).1.2
def act (z : Data) (x : ℝ) := (B.f z x).2.2

theorem dpos (hz : z ∈ B.D) (hx : x ∈ B.I) :
    HasDerivAt (B.pos z) (B.vel z x) x :=
  proj₁ (proj₁ (B.ode z hz x hx))

theorem dvel (hz : z ∈ B.D) (hx : x ∈ B.I) :
    HasDerivAt (B.vel z) (accelAt μ V H W (x,B.pos z x)) x := by
  have hd : HasDerivAt (B.vel z) (accelAt μ V H W ((B.f z x).2.1,B.pos z x)) x :=
    proj₂ (proj₁ (B.ode z hz x hx))
  rwa [B.clock hz hx] at hd

theorem dact (hz : z ∈ B.D) (hx : x ∈ B.I) :
    HasDerivAt (B.act z) (straight μ V H W x (x+B.pos z x) (1+B.vel z x)) x := by
  have hd : HasDerivAt (B.act z)
      (straight μ V H W (B.f z x).2.1 ((B.f z x).2.1+B.pos z x) (1+B.vel z x)) x :=
    proj₂ (proj₂ (B.ode z hz x hx))
  rwa [B.clock hz hx] at hd

theorem matches_lift (h : FlowPrinciple) (hr : Regular μ T V H W)
    (hv : Extremal μ T c V H W v) (hz : (v 0,deriv v 0) ∈ B.D) :
    EqOn (B.f (v 0,deriv v 0)) (lift μ V H W v) B.I :=
  unique h (analytic_field hr) B.cv B.zero (B.ode _ hz) (fun t _ => lift_ode hr hv t)
    ((B.init _ hz).trans lift_zero.symm)

end Box
end ReturnIVP
end PrimePeriod.Rigidity
