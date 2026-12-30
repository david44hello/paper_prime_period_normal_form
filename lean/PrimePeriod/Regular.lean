-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import PrimePeriod.Action
@[expose] public section
noncomputable section
open Set Filter Topology Finset
namespace PrimePeriod

theorem change_analytic {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {L : Edge} {μ R : ℝ} {U : Set ℝ} (C : Chart L μ U R)
    {y t s b : E → ℝ} {x : E}
    (hy : AnalyticAt ℝ y x) (ht : AnalyticAt ℝ t x)
    (hs : AnalyticAt ℝ s x) (hb : AnalyticAt ℝ b x)
    (hu : t x ∈ U) (hr : |amp μ (s x) (b x)| < R) :
    AnalyticAt ℝ (fun z ↦ change C.a μ (y z) (t z) (s z) (b z)) x := by
  have hμ : AnalyticAt ℝ (fun _ : E ↦ μ) x := analyticAt_const
  have ha : AnalyticAt ℝ (fun z ↦ amp μ (s z) (b z)) x :=
    hs.mul (hμ.mul hb).rexp
  let g : E → ℝ × ℝ × ℝ :=
    fun z ↦ (y z + b z, amp μ (s z) (b z), t z)
  have hg : AnalyticAt ℝ g x :=
    (hy.add hb).prod (ha.prod ht)
  have hC : AnalyticAt ℝ (vertexMap C.a) (g x) :=
    (C.regular (t x) hu (y x + b x) (amp μ (s x) (b x)) hr).1
  have hcomp := hC.comp hg
  exact hb.add hcomp

theorem change_regular_near {L : Edge} {μ R : ℝ} {U : Set ℝ} (C : Chart L μ U R)
    {t : ℝ} (ht : t ∈ U) (y : ℝ) :
    ∀ᶠ v : (ℝ × ℝ × ℝ) × ℝ in 𝓝 ((y,t,0),0),
      deriv (change C.a μ v.1.1 v.1.2.1 v.1.2.2) v.2 ≠ 0 := by
  let p : (ℝ × ℝ × ℝ) × ℝ := ((y,t,0),0)
  let F : (ℝ × ℝ × ℝ) × ℝ → ℝ :=
    fun v ↦ change C.a μ v.1.1 v.1.2.1 v.1.2.2 v.2
  have hF : AnalyticAt ℝ F p := by
    have h₁ : AnalyticAt ℝ (fun v : (ℝ × ℝ × ℝ) × ℝ ↦ v.1) p :=
      analyticAt_fst
    have h₂ : AnalyticAt ℝ (fun v : (ℝ × ℝ × ℝ) × ℝ ↦ v.1.2) p :=
      analyticAt_snd.comp h₁
    have hy : AnalyticAt ℝ (fun v : (ℝ × ℝ × ℝ) × ℝ ↦ v.1.1) p :=
      analyticAt_fst.comp h₁
    have ht' : AnalyticAt ℝ (fun v : (ℝ × ℝ × ℝ) × ℝ ↦ v.1.2.1) p :=
      analyticAt_fst.comp h₂
    have hs : AnalyticAt ℝ (fun v : (ℝ × ℝ × ℝ) × ℝ ↦ v.1.2.2) p :=
      analyticAt_snd.comp h₂
    have hb : AnalyticAt ℝ (fun v : (ℝ × ℝ × ℝ) × ℝ ↦ v.2) p :=
      analyticAt_snd
    exact change_analytic C hy ht' hs hb ht (by simpa [p, amp] using C.pos)
  have hderiv : ∀ v : (ℝ × ℝ × ℝ) × ℝ, AnalyticAt ℝ F v →
      deriv (change C.a μ v.1.1 v.1.2.1 v.1.2.2) v.2 =
        fderiv ℝ F v (0,1) := by
    intro v hv
    let line : ℝ → (ℝ × ℝ × ℝ) × ℝ := fun w ↦ (v.1, w)
    have hline : HasDerivAt line (0,1) v.2 := by
      exact (hasDerivAt_const v.2 v.1).prodMk (hasDerivAt_id' v.2)
    have houter : HasFDerivAt F (fderiv ℝ F v) (line v.2) :=
      hv.differentiableAt.hasFDerivAt
    have hd := houter.comp_hasDerivAt v.2 hline
    exact hd.deriv
  have hcont : ContinuousAt (fun v ↦ fderiv ℝ F v (0,1)) p :=
    hF.fderiv.continuousAt.clm_apply continuousAt_const
  have hne : fderiv ℝ F p (0,1) ≠ 0 := by
    rw [← hderiv p hF]
    change deriv (change C.a μ y t 0) 0 ≠ 0
    have hzero : change C.a μ y t 0 = id := by
      funext w
      simp [change, amp, (C.zero t ht (y + w)).1]
    rw [hzero, (hasDerivAt_id (0 : ℝ)).deriv]
    exact one_ne_zero
  filter_upwards [hF.eventually_analyticAt, hcont.eventually_ne hne] with v hv hv'
  rw [hderiv v hv]
  exact hv'

end PrimePeriod
