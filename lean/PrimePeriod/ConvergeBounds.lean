-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Mathlib
public import PrimePeriod.ConvergeJet

@[expose] public section
noncomputable section

namespace PrimePeriod.Converge
open Set Metric Filter Topology
open scoped NNReal


/-! Vanishing on real steps propagates to a common complex neighborhood.
Then the local estimates and the finite chain rule apply with uniform constants. -/

open scoped ContDiff

variable {F : Nonlinearity} {M : Multiplier} {a : ℝ}

lemma continue_zero {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
    {f : ℂ → E} (h : AnalyticAt ℂ f (a:ℂ)) (hz : ∀ᶠ t : ℝ in 𝓝 a, f t = 0) :
    ∀ᶠ t : ℂ in 𝓝 (a : ℂ), f t = 0 := by
  apply h.frequently_zero_iff_eventually_zero.mp
  have ht : Tendsto Complex.ofReal (𝓝[≠] a) (𝓝[≠] (a : ℂ)) :=
    Complex.continuous_ofReal.continuousWithinAt.tendsto_nhdsWithin
      (fun r hr => fun he => hr (Complex.ofReal_injective he))
  intro he
  obtain ⟨r, hr, hr'⟩ := ((ht.eventually he).and
    (hz.filter_mono nhdsWithin_le_nhds)).exists
  exact hr hr'

lemma complex_flat (h : AnalyticAt ℂ (total F) (a,0,0))
    (h₀ : ∀ᶠ t : ℝ in 𝓝 a, Flat F t) :
    ∀ᶠ t : ℂ in 𝓝 (a : ℂ), Flat F t := by
  have hg : AnalyticAt ℂ (fun t => F t 0 0) (a:ℂ) :=
    h.comp (f := fun t => (t,0,0)) (analyticAt_id.prod analyticAt_const)
  have hd : AnalyticAt ℂ (fun t => fderiv ℂ (F t 0) 0) (a:ℂ) :=
    (stateD_smooth (k := ω) h).analyticAt.comp (f := fun t => (t,0,0))
      (analyticAt_id.prod analyticAt_const)
  have hc : ContinuousAt (fun t : ℂ => (t,(0:ℂ),(0:State))) (a:ℂ) := by fun_prop
  filter_upwards [continue_zero hg (h₀.mono fun _ ht => ht.1),
    continue_zero hd (h₀.mono fun _ ht => ht.2.fderiv), hc.eventually h.eventually_analyticAt]
    with t ht hd' ha
  exact ⟨ht, hd' ▸ (analytic_state ha).differentiableAt.hasFDerivAt⟩

theorem realize_bounds (h : AnalyticAt ℂ (total F) (a,0,0))
    (h₀ : ∀ᶠ t : ℝ in 𝓝 a, Flat F t) (hm : AnalyticAt ℂ M (a:ℂ))
    (hn : M a unitMode 0 ≠ 0) :
    ∃ U : Set ℂ, IsOpen U ∧ (a:ℂ) ∈ U ∧ (∀ V : Set ℂ, IsOpen V → V ⊆ U → TaylorRule V F (taylorJet F)) ∧
      ∃ m μ H R : ℝ, EdgeBounds U M F m μ H R := by
  have hf := complex_flat h h₀
  obtain ⟨H,R,hH,hR,he⟩ := uniform_estimates h hf
  have hc : ContinuousAt (fun t : ℂ => M t unitMode 0) (a:ℂ) :=
    avg.continuous.continuousAt.comp (hm.continuousAt.clm_apply continuousAt_const)
  have hrec := hc.norm.inv₀ (norm_ne_zero_iff.mpr hn)
  have hmap : ContinuousAt (fun t : ℂ => (t,(0:ℂ),(0:State))) (a:ℂ) := by fun_prop
  have hall := hf.and (he.and ((hmap.eventually h.eventually_analyticAt).and
    (hm.eventually_analyticAt.and ((hc.eventually_ne hn).and
      ((hm.continuousAt.norm.eventually (gt_mem_nhds (lt_add_one _))).and
        (hrec.eventually (gt_mem_nhds (lt_add_one _))))))))
  obtain ⟨U, hsub, ho, ha⟩ := _root_.eventually_nhds_iff.mp hall
  refine ⟨U, ho, ha, fun _ hV hv => taylorJet_rule hV (fun t ht => (hsub t (hv ht)).2.2.1)
    (fun t ht => (hsub t (hv ht)).1), ‖M a‖+1, ‖M a unitMode 0‖⁻¹ + 1, H, R,
    by positivity, by positivity, hH, hR, ?_, ?_, ?_, ?_, ?_⟩
  · exact fun t ht => (hsub t ht).2.2.2.1.differentiableAt.differentiableWithinAt
  · exact fun t ht => (hsub t ht).2.2.2.2.1
  · exact fun t ht => (hsub t ht).2.2.2.2.2.1.le
  · exact fun t ht => (hsub t ht).2.2.2.2.2.2.le
  exact fun t ht => (hsub t ht).2.1

lemma EdgeBounds.shrink {U V : Set ℂ} {m μ H S R : ℝ}
    (h : EdgeBounds U M F m μ H R) (hv : V ⊆ U) (hS : 0 < S) (hs : S ≤ R) :
    EdgeBounds V M F m μ H S := by
  refine ⟨h.mpos,h.μpos,h.Hpos,hS,h.hol.mono hv,
    fun t ht => h.nonzero t (hv ht), fun t ht => h.mult t (hv ht),
    fun t ht => h.mean t (hv ht), ?_⟩
  intro t ht
  have he := h.estimates t (hv ht)
  exact ⟨he.diff.mono (Set.prod_mono (closedBall_subset_closedBall hs)
    (closedBall_subset_closedBall hs)), fun s h₁ x h₂ => he.size s (h₁.trans hs) x (h₂.trans hs),
    fun s h₁ r hr => he.lip s (h₁.trans hs) r (hr.trans hs)⟩

end PrimePeriod.Converge
