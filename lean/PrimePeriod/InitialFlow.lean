-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import PrimePeriod.InitialUniform
@[expose] public section
noncomputable section
open Set Filter Topology
namespace PrimePeriod.Rigidity.Initial

variable {A C B : ℝ → ℝ} {μ T δ τ y r p : ℝ} {F : Space → Space} {v : Space}
attribute [local fun_prop] analyticAt_fst analyticAt_snd

def inside (T δ : ℝ) (p : Params) (x : ℝ) : Prop :=
  |p.1.2| < δ ∧ |p.2| < δ ∧ x - p.1.1 ∈ window T δ

open Classical in
def path (F : Space → Space) (T δ : ℝ) (p : Params) (x : ℝ) : Space :=
  if inside T δ p x then orbit F T δ (init p) (x-p.1.1) else 0

theorem inside_eventually {p : Params} {x : ℝ} (hi : inside T δ p x) :
    ∀ᶠ w : Params × ℝ in 𝓝 (p,x), inside T δ w.1 w.2 := by
  have h1 : Continuous (fun w : Params × ℝ ↦ |w.1.1.2|) := by fun_prop
  have h2 : Continuous (fun w : Params × ℝ ↦ |w.1.2|) := by fun_prop
  have h3 : Continuous (fun w : Params × ℝ ↦ w.2-w.1.1.1) := by fun_prop
  exact ((h1.tendsto (p,x)).eventually (gt_mem_nhds hi.1)).and
    (((h2.tendsto (p,x)).eventually (gt_mem_nhds hi.2.1)).and
      ((h3.tendsto (p,x)).eventually (eventually_mem_set.mpr (isOpen_Ioo.mem_nhds hi.2.2))))

theorem path_reg (hf : ∀ v, AnalyticAt ℝ F v) (ht : 0 < T) (hd : 0 < δ)
    {p : Params} {x : ℝ} (hi : inside T δ p x) (ha : Available F T δ (init p)) :
    AnalyticAt ℝ (Function.uncurry (path F T δ)) (p,x) := by
  let g := fun q : Params × ℝ ↦ (init q.1,q.2-q.1.1.1)
  have hg : AnalyticAt ℝ g (p,x) := by unfold g init; fun_prop
  apply ((ha.reg hf ht hd hi.2.2).comp_of_eq hg rfl).congr
  filter_upwards [inside_eventually hi] with w hw
  exact (show path F T δ w.1 w.2 = _ from if_pos hw).symm

theorem time_coord {u : ℝ → ℝ} (hT : 0 < T) (hd : 0 < δ)
    (h : ∀ x ∈ window T δ, HasDerivAt u 0 x) (hx : τ ∈ window T δ) : u τ = u 0 :=
  isOpen_Ioo.is_const_of_deriv_eq_zero isPreconnected_Ioo
    (fun x hx ↦ (h x hx).differentiableAt.differentiableWithinAt)
    (fun x hx ↦ (h x hx).deriv) hx (window_contains hd (left_mem_Icc.mpr hT.le))

theorem coords (ht : 0 < T) (hd : 0 < δ)
    {u : ℝ → Space} (hu : Sol (field A C B μ) T δ v u) (hτ : τ ∈ window T δ) :
    (u τ).1.1 = v.1.1 + τ ∧ (u τ).1.2 = v.1.2 := by
  have h1 (x : ℝ) (hx : x ∈ window T δ) : HasDerivAt (fun t ↦ (u t).1.1 - t) 0 x := by
    have hh := ((ContinuousLinearMap.fst ℝ ℝ ℝ).comp
      (ContinuousLinearMap.fst ℝ (ℝ × ℝ) (ℝ × ℝ))).hasFDerivAt.comp_hasDerivAt x (hu.solves _ hx)
    have he : HasDerivAt (fun t ↦ (u t).1.1) 1 x := hh
    simpa only [sub_self] using! he.sub (hasDerivAt_id' x)
  have h2 (x : ℝ) (hx : x ∈ window T δ) : HasDerivAt (fun t ↦ (u t).1.2) 0 x :=
    ((ContinuousLinearMap.snd ℝ ℝ ℝ).comp
      (ContinuousLinearMap.fst ℝ (ℝ × ℝ) (ℝ × ℝ))).hasFDerivAt.comp_hasDerivAt x (hu.solves _ hx)
  have he := time_coord ht hd h1 hτ
  have he' := time_coord ht hd h2 hτ
  rw [hu.initial,sub_zero] at he
  rw [hu.initial] at he'
  exact ⟨sub_eq_iff_eq_add.mp he,he'⟩

theorem path_ode (hT : 0 < T) (hd : 0 < δ) (a : Params) (x : ℝ)
    (hi : inside T δ a x) (ha : Available (field A C B μ) T δ (init a)) :
    let b := path (field A C B μ) T δ a
    let X := a.1.2 * (b x).2.1
    HasDerivAt (fun t ↦ (b t).2.1)
      (invMass A x X * (b x).2.2 + drift C μ x X) x ∧
    HasDerivAt (fun t ↦ (b t).2.2)
      (a.1.2 * (quad A x X * (b x).2.2^2 - linear C μ x X * (b x).2.2 - source B μ x X)) x := by
  intro b X
  let f := field A C B μ
  let w := orbit f T δ (init a)
  have hpath : b =ᶠ[𝓝 x] (fun t ↦ w (t-a.1.1)) := by
    filter_upwards [(continuous_const.prodMk continuous_id : Continuous (fun t : ℝ ↦ (a,t))).continuousAt.eventually
      (inside_eventually hi)] with t ht
    exact if_pos ht
  have hbx := hpath.self_of_nhds
  have hdw : HasDerivAt b (f (b x)) x := by
    rw [hbx]
    have hh := (ha.sol.solves _ hi.2.2).scomp x ((hasDerivAt_id' x).sub_const a.1.1)
    exact (by simpa only [one_smul] using! hh :
      HasDerivAt (fun t ↦ w (t-a.1.1)) (f (w (x-a.1.1))) x).congr_of_eventuallyEq hpath
  have hp : (b x).1.1 = x ∧ (b x).1.2 = a.1.2 := by
    rw [hbx]
    simpa only [init,add_sub_cancel] using! coords hT hd ha.sol hi.2.2
  have dv := ((ContinuousLinearMap.fst ℝ ℝ ℝ).comp
    (ContinuousLinearMap.snd ℝ (ℝ × ℝ) (ℝ × ℝ))).hasFDerivAt.comp_hasDerivAt x hdw
  have dz := ((ContinuousLinearMap.snd ℝ ℝ ℝ).comp
    (ContinuousLinearMap.snd ℝ (ℝ × ℝ) (ℝ × ℝ))).hasFDerivAt.comp_hasDerivAt x hdw
  change HasDerivAt (fun t ↦ (b t).2.1) (f (b x)).2.1 x at dv
  change HasDerivAt (fun t ↦ (b t).2.2) (f (b x)).2.2 x at dz
  simp only [f,field,hp.1,hp.2] at dv dz
  exact ⟨dv,dz⟩

theorem path_shift (h : Data A C B T μ) (hd : 0 < δ)
    (ha : ∀ y, Uniform (field A C B μ) T δ y) (x y r p : ℝ) :
    (path (field A C B μ) T δ ((y+T,r),p) (x+T)).2 =
      (path (field A C B μ) T δ ((y,r),p) x).2 := by
  have he : inside T δ ((y+T,r),p) (x+T) ↔ inside T δ ((y,r),p) x := by
    simp [inside]
  by_cases hh : inside T δ ((y,r),p) x
  · have hs := Sol.translate h (ha y r p hh.1 hh.2.1).sol 1
    have hs' := (ha (y+T) r p hh.1 hh.2.1).sol
    have hinit : ((y,r), (0:ℝ),p) + shift ((1:ℤ) • T) = ((y+T,r),0,p) := by simp [shift]
    rw [hinit] at hs
    have hu := hs'.unique hs (analytic_field h) h.period hd hh.2.2
    simp only [path, he.mpr hh, hh, ite_true,init,add_sub_add_right_eq_sub]
    have heq := congrArg Prod.snd hu
    simpa [shift,show ((0:ℝ),(0:ℝ)) = (0 : ℝ × ℝ) by rfl] using heq
  · simp [path,he,hh]

theorem initial_flow (hflow : FlowPrinciple) : InitialFlowGap := by
  intro A C B T μ h
  obtain ⟨δ,hd,ha⟩ := common_window hflow h
  let f := field A C B μ
  let g := path f T δ
  have hi {y r p x : ℝ} (hr : |r| < δ) (hp : |p| < δ) (hx : x ∈ Icc y (y+T)) :
      inside T δ ((y,r),p) x :=
    ⟨hr,hp,window_contains hd ⟨sub_nonneg.mpr hx.1,by linarith [hx.2]⟩⟩
  refine ⟨{
    δ := δ
    pos := hd
    v := fun p x ↦ (g p x).2.1
    z := fun p x ↦ (g p x).2.2
    init := ?_
    perV := fun y r p x ↦ congrArg Prod.fst (path_shift h hd ha x y r p)
    perZ := fun y r p x ↦ congrArg Prod.snd (path_shift h hd ha x y r p)
    regV := ?_
    regZ := ?_
    dv := fun y r p x hr hp hx ↦ (path_ode h.period hd _ x (hi hr hp hx) (ha y r p hr hp)).1
    dz := fun y r p x hr hp hx ↦ (path_ode h.period hd _ x (hi hr hp hx) (ha y r p hr hp)).2
  }⟩
  · intro y r p hr hp
    have h0 := hi hr hp (left_mem_Icc.mpr (show y ≤ y + T by linarith [h.period]))
    simp only [g,path,h0,ite_true,sub_self,init,f,(ha y r p hr hp).sol.initial,and_self]
  · intro y r p x hr hp hx
    exact analyticAt_fst.comp (analyticAt_snd.comp (path_reg (analytic_field h) h.period hd
      (hi hr hp hx) (ha y r p hr hp)))
  · intro y r p x hr hp hx
    exact analyticAt_snd.comp (analyticAt_snd.comp (path_reg (analytic_field h) h.period hd
      (hi hr hp hx) (ha y r p hr hp)))

end PrimePeriod.Rigidity.Initial
