-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Mathlib
public import PrimePeriod.ConvergeInsensitivity

@[expose] public section
noncomputable section

namespace PrimePeriod.Converge
open Set Metric Filter Topology
open scoped NNReal


open PrimePeriod.Passage (tcoef)

/-- Scalar vertex coordinates at fixed phase and fixed step. -/
def atStep (f : Scalar) (a t y : ℝ) (v : Triple) := f (y,coords (t-a) v.1 v.2.1 v.2.2)

structure StepChart (L : Edge) (lam a t : ℝ) (f g : Scalar) : Prop where
  flat : ScalarFlat f (t-a) ∧ ScalarFlat g (t-a)
  analytic : ∀ y, AnalyticAt ℝ (atStep f a t y) 0 ∧ AnalyticAt ℝ (atStep g a t y) 0
  law : ∀ᶠ v : Triple in 𝓝 0, ∀ y,
    let d := (curvature L y t)⁻¹ * v.2.2 + atStep f a t y v
    v.2.2 = momentumAt L lam y t v.1 v.2.1 d ∧
    atStep g a t y v = forceAt L lam y t v.1 v.2.1 d

variable {L : Edge} {I : Set ℝ} {a t y lam : ℝ} {b f g : Scalar}

lemma PeriodicGerm.uniform (hf : PeriodicGerm f) :
    ∀ᶠ x in 𝓝 (0 : Vars), ∀ y, AnalyticAt ℝ f (y,x) :=
  uniform_periodic (P := fun q => AnalyticAt ℝ f q)
    (fun y => (hf.analytic y).eventually_analyticAt) (periodic_analyticAt hf.per)

lemma ScalarChart.steps (h : ScalarChart L lam a b f g) :
    ∀ᶠ t in 𝓝 a, StepChart L lam a t f g := by
  let arg := fun t => coords (t-a) 0 0 0
  have hc : ContinuousAt (fun t => t-a) a := by fun_prop
  have hc' : Tendsto (fun t : ℝ => t-a) (𝓝 a) (𝓝 0) := by
    rw [← sub_self a]; exact hc
  have ht : Tendsto arg (𝓝 a) (𝓝 0) := by
    have hh : ContinuousAt arg a := coord_center hc continuousAt_const continuousAt_const continuousAt_const
    have he : arg a = 0 := by simp [arg,coords_zero]
    exact he ▸ hh.tendsto
  filter_upwards [hc'.eventually h.flat, ht.eventually h.fst.uniform,
    ht.eventually h.snd.uniform, ht.eventually h.law.eventually_nhds] with t h₀ hf hg hl
  let ix := fun v : Triple => coords (t-a) v.1 v.2.1 v.2.2
  have hi : AnalyticAt ℝ ix 0 := coord_analytic analyticAt_const analyticAt_fst
    (analyticAt_fst.comp analyticAt_snd) (analyticAt_snd.comp analyticAt_snd)
  refine ⟨h₀, fun y => ⟨(hf y).comp (f := fun v => (y,ix v)) (analyticAt_const.prod hi),
    (hg y).comp (f := fun v => (y,ix v)) (analyticAt_const.prod hi)⟩, ?_⟩
  filter_upwards [hi.continuousAt.eventually hl] with v hv y
  have hq := hv y
  change curvature L y (a+(t-a)) * b (y,coords (t-a) 0 0 0) = 1 ∧
    v.2.2 = momentumAt L lam y (a+(t-a)) v.1 v.2.1
      (b (y,coords (t-a) 0 0 0)*v.2.2 + atStep f a t y v) ∧
    atStep g a t y v = forceAt L lam y (a+(t-a)) v.1 v.2.1
      (b (y,coords (t-a) 0 0 0)*v.2.2 + atStep f a t y v) at hq
  rw [add_sub_cancel] at hq
  have he := inv_eq_of_mul_eq_one_right hq.1
  rw [he]
  exact hq.2

lemma step_unique (h : Admissible L I) (ht : t ∈ I) (lam y : ℝ)
    {u p d e : ℝ → ℝ} (hu : Tendsto u (𝓝 0) (𝓝 0)) (hp : Tendsto p (𝓝 0) (𝓝 0))
    (hd : Tendsto d (𝓝 0) (𝓝 0)) (he : Tendsto e (𝓝 0) (𝓝 0))
    (hd' : ∀ᶠ s in 𝓝 0, p s = momentumAt L lam y t s (u s) (d s))
    (he' : ∀ᶠ s in 𝓝 0, p s = momentumAt L lam y t s (u s) (e s)) :
    d =ᶠ[𝓝 0] e := by
  let H := fun q : Triple × ℝ => momentumAt L lam y t q.1.1 q.1.2.1 q.2 - q.1.2.2
  have hH : AnalyticAt ℝ H (0,0) := by
    have h₁ : AnalyticAt ℝ (fun q : Triple × ℝ => q.1.1) (0,0) := analyticAt_fst.comp analyticAt_fst
    have h₂ : AnalyticAt ℝ (fun q : Triple × ℝ => q.1.2) (0,0) := analyticAt_snd.comp analyticAt_fst
    exact (partials_analytic (lam := lam) (L := L) (Y := fun _ => y) (T := fun _ => t)
      (by simpa using (h t ht y).1) analyticAt_const analyticAt_const h₁
      (analyticAt_fst.comp h₂) analyticAt_snd).1.fun_sub (analyticAt_snd.comp h₂)
  have h₀ : H (0,0) = 0 := by simp [H,Admissible_momentum h ht]
  have hr : deriv (fun r => H (0,r)) 0 ≠ 0 := by
    have hx : (fun r => H (0,r)) = momentumAt L lam y t 0 0 := by funext; simp [H]
    rw [hx,momentum_deriv]
    exact (Admissible_curvature h ht y).ne'
  obtain ⟨U,V,_,hU,hu₀,hV,hv₀,_,_,_,hi⟩ := hH.exists_analyticOnNhd_implicit_scalar h₀ hr
  have hg : Tendsto (graph u p) (𝓝 0) (𝓝 0) := tendsto_id.prodMk_nhds (hu.prodMk_nhds hp)
  filter_upwards [hg.eventually (hU.eventually_mem hu₀), hd.eventually (hV.eventually_mem hv₀),
    he.eventually (hV.eventually_mem hv₀), hd', he'] with s hs h₁ h₂ h₃ h₄
  exact ((hi _ hs _ h₁).mp (sub_eq_zero.mpr h₃.symm)).trans
    ((hi _ hs _ h₂).mp (sub_eq_zero.mpr h₄.symm)).symm

lemma stage_analytic (h : Admissible L I) (ht : t ∈ I) (lam : ℝ)
    {A : Stage} (ha : ∀ y, AnalyticAt ℝ (A y) 0) (hz : ∀ y, A y 0 = 0) (y : ℝ) :
    AnalyticAt ℝ (stageP L lam t A y) 0 ∧ AnalyticAt ℝ (stageG L lam t A y) 0 := by
  have hd : AnalyticAt ℝ (diffStage A y t) 0 := (ha _).fun_sub (ha _)
  exact partials_analytic (lam := lam) (Y := fun _ => y) (T := fun _ => t) (S := id) (L := L)
    (by simpa [diffStage,hz] using (h t ht y).1)
    analyticAt_const analyticAt_const analyticAt_id (ha y) hd

lemma stage_equations (h : Admissible L I) (ht : t ∈ I)
    (hc : StepChart L lam a t f g) {A : Stage} (ha : ∀ y, AnalyticAt ℝ (A y) 0)
    (hz : ∀ y, A y 0 = 0) (y : ℝ) :
    let v := graph (A y) (stageP L lam t A y)
    diffStage A y t =ᶠ[𝓝 0] (fun s => (curvature L y t)⁻¹ * stageP L lam t A y s +
      atStep f a t y (v s)) ∧
    stageG L lam t A y =ᶠ[𝓝 0] atStep g a t y ∘ v := by
  let p := stageP L lam t A y
  let v := graph (A y) p
  let d := diffStage A y t
  let e := fun s => (curvature L y t)⁻¹ * p s + atStep f a t y (v s)
  have hp : AnalyticAt ℝ p 0 := (stage_analytic h ht lam ha hz y).1
  have hp₀ : p 0 = 0 := by simp [p,stageP,diffStage,hz,Admissible_momentum h ht]
  have hv : AnalyticAt ℝ v 0 := graph_analytic (ha y) hp
  have hv₀ : v 0 = 0 := by simp [v,graph,hz,hp₀]
  have hd : AnalyticAt ℝ d 0 := (ha _).fun_sub (ha _)
  have hd₀ : d 0 = 0 := by simp [d,diffStage,hz]
  have he : AnalyticAt ℝ e 0 := (analyticAt_const.fun_mul hp).fun_add
    ((hc.analytic y).1.comp_of_eq hv hv₀)
  have he₀ : e 0 = 0 := by
    change (curvature L y t)⁻¹ * p 0 + atStep f a t y (v 0) = 0
    rw [hp₀,hv₀,mul_zero,zero_add]
    exact hc.flat.1.zero y
  have htend : Tendsto v (𝓝 0) (𝓝 0) := hv₀ ▸ hv.continuousAt.tendsto
  have hl := htend.eventually hc.law
  have tends {r : ℝ → ℝ} (hr : AnalyticAt ℝ r 0) (hz' : r 0 = 0) :
      Tendsto r (𝓝 0) (𝓝 0) := by simpa only [hz'] using hr.continuousAt.tendsto
  have heq : d =ᶠ[𝓝 0] e := step_unique (p := p) h ht lam y (tends (ha y) (hz y))
    (tends hp hp₀) (tends hd hd₀)
    (tends he he₀) (Eventually.of_forall fun _ => rfl)
    (hl.mono fun _ hh => (hh y).1)
  refine ⟨heq, ?_⟩
  filter_upwards [heq,hl] with s hs hh
  change forceAt L lam y t s (A y s) (d s) = atStep g a t y (v s)
  rw [hs]
  exact (hh y).2.symm

variable {u p : Rows}

theorem Centered.divided (hs : Centered L lam I u p) (h : Admissible L I)
    (ht : t ∈ I) (hc : StepChart L lam a t f g) (j : ℕ) (y : ℝ) :
    u j (y+t) t - u j y t = (curvature L y t)⁻¹ * p j y t + scalarRhs f a u p j y t ∧
    p j y t - p j (y-t) t = scalarRhs g a u p j y t := by
  obtain ⟨A,hA⟩ := hs.stages t ht j
  have ha (z) := (hA z).1
  have hz (z) : A z 0 = 0 := by
    simpa [tcoef,hs.disp_zero t ht] using (hA z).2.1 0 (Nat.zero_le j)
  obtain ⟨hd,hg⟩ := stage_equations h ht hc ha hz y
  obtain ⟨hp,hg'⟩ := stage_analytic h ht lam ha hz y
  obtain ⟨_,hu,hm,hbal⟩ := hA y
  have hf' := truncate_substitution (hc.analytic y).1 (hc.flat.1.disp y) (hc.flat.1.mom y)
    (ha y) hp hu hm (hs.disp_zero _ ht _) (hs.mom_zero _ ht _)
  have hG := truncate_substitution (hc.analytic y).2 (hc.flat.2.disp y) (hc.flat.2.mom y)
    (ha y) hp hu hm (hs.disp_zero _ ht _) (hs.mom_zero _ ht _)
  refine ⟨?_, hbal.trans ((Passage.Taylor.tcoef_congr hg j).trans hG)⟩
  have hv : graph (A y) (stageP L lam t A y) 0 = 0 := by
    simp [graph,hz,stageP,diffStage,Admissible_momentum h ht]
  have hfun := (hc.analytic y).1.comp_of_eq (graph_analytic (ha y) hp) hv
  have hdiff : tcoef (diffStage A y t) j = u j (y+t) t - u j y t := by
    rw [← (hA (y+t)).2.1 j le_rfl, ← hu j le_rfl]
    unfold tcoef diffStage
    rw [iteratedDeriv_fun_sub (ha _).contDiffAt (ha _).contDiffAt, sub_div]
  rw [← hdiff, Passage.Taylor.tcoef_congr hd, ← hm j le_rfl]
  change _ = _ + realCoeff (atStep f a t y ∘ graph (truncReal u j y t) (truncReal p j y t)) j
  rw [← hf']
  unfold tcoef
  simp only [Function.comp_def] at hfun ⊢
  rw [iteratedDeriv_fun_add (analyticAt_const.fun_mul hp).contDiffAt hfun.contDiffAt,
    iteratedDeriv_const_mul _ hp.contDiffAt, add_div, mul_div_assoc]

end PrimePeriod.Converge
