-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Mathlib
public import PrimePeriod.RigidityShooting

@[expose] public section
noncomputable section
namespace PrimePeriod.Rigidity

open Filter Set Function
open scoped Topology

/-- Uniformity in the phase on one compact period, then on all translates. -/
theorem uniform_near {E : Type*} [NormedAddCommGroup E] {T : ℝ} (hT : 0 < T)
    (P : E → ℝ → Prop) (hp : ∀ t, Periodic (P t) T)
    (h : ∀ y, ∀ᶠ z : E × ℝ in 𝓝 (0,y), P z.1 z.2) :
    ∃ δ > (0:ℝ), ∀ t, ‖t‖ < δ → ∀ y, P t y := by
  have he : ∀ᶠ t in 𝓝 (0:E), ∀ y ∈ Icc 0 T, P t y :=
    isCompact_Icc.eventually_forall_of_forall_eventually fun y _ => h y
  obtain ⟨δ,hδ,h'⟩ := Metric.eventually_nhds_iff.mp he
  refine ⟨δ,hδ,fun t ht y => ?_⟩
  obtain ⟨n,hn,_⟩ := existsUnique_add_zsmul_mem_Ico hT y 0
  rw [zero_add] at hn
  rw [← (hp t).zsmul n y]
  exact h' (by simpa using ht) _ (Ico_subset_Icc_self hn)

variable {T : ℝ} {g : (ℝ × ℝ) × ℝ → ℝ}

/-- The endpoint displacement is periodic in the starting phase and
transverse to the initial momentum at r = 0. -/
structure InitialMap (T : ℝ) (g : (ℝ × ℝ) × ℝ → ℝ) : Prop where
  period : 0 < T
  per : ∀ y r p, g ((y+T,r),p) = g ((y,r),p)
  zero : ∀ y, g ((y,0),0) = 0
  analytic : ∀ y, AnalyticAt ℝ g ((y,0),0)
  trans : ∀ y, fderiv ℝ g ((y,0),0) (0,1) ≠ 0

theorem InitialMap.unique (h : InitialMap T g) :
    ∃ δ > (0:ℝ), ∀ y r p q, |r| < δ → |p| < δ → |q| < δ →
      g ((y,r),p) = 0 → g ((y,r),q) = 0 → p = q := by
  let P := fun t : ℝ × ℝ × ℝ => fun y : ℝ =>
    g ((y,t.1),t.2.1) = 0 → g ((y,t.1),t.2.2) = 0 → t.2.1 = t.2.2
  have hp : ∀ t, Periodic (P t) T := fun t y => by simp only [P,h.per]
  have he (y : ℝ) : ∀ᶠ z : (ℝ × ℝ × ℝ) × ℝ in 𝓝 (0,y), P z.1 z.2 := by
    obtain ⟨s,_,_,_,hs⟩ := implicit_slope g (y,0) 0 (h.analytic y) (h.zero y) (h.trans y)
    have h₁ : Continuous (fun z : (ℝ × ℝ × ℝ) × ℝ => ((z.2,z.1.1),z.1.2.1)) := by fun_prop
    have h₂ : Continuous (fun z : (ℝ × ℝ × ℝ) × ℝ => ((z.2,z.1.1),z.1.2.2)) := by fun_prop
    filter_upwards [(h₁.tendsto (0,y)).eventually hs,(h₂.tendsto (0,y)).eventually hs]
      with z hz hz' h₁ h₂
    exact (hz h₁).symm.trans (hz' h₂)
  obtain ⟨δ,hδ,hp'⟩ := uniform_near h.period P hp he
  refine ⟨δ,hδ,fun y r p q hr h₁ h₂ => hp' (r,p,q) ?_ y⟩
  simpa [Prod.norm_def] using And.intro hr (And.intro h₁ h₂)

def LocalRoot (g : (ℝ × ℝ) × ℝ → ℝ) (δ : ℝ) (z : ℝ × ℝ) : Prop :=
  ∃ f : ℝ × ℝ → ℝ, AnalyticAt ℝ f z ∧ ∀ᶠ t in 𝓝 z, |f t| < δ ∧ g (t,f t) = 0

theorem LocalRoot.shift {δ y r : ℝ} (h : InitialMap T g) (n : ℤ)
    (hn : LocalRoot g δ (y+n • T,r)) : LocalRoot g δ (y,r) := by
  obtain ⟨f,hf,he⟩ := hn
  let j : ℝ × ℝ → ℝ × ℝ := fun t => (t.1+n • T,t.2)
  have hj : AnalyticAt ℝ j (y,r) := (analyticAt_fst.add analyticAt_const).prod analyticAt_snd
  refine ⟨f ∘ j,hf.comp (f := j) hj,?_⟩
  filter_upwards [hj.continuousAt.eventually he] with z hz
  have hp : Periodic (fun t => g ((t,z.2),f (j z))) T := fun t => h.per t _ _
  exact ⟨hz.1,(hp.zsmul n z.1).symm.trans hz.2⟩

theorem InitialMap.local_uniform (h : InitialMap T g) {δ : ℝ} (hd : 0 < δ) :
    ∃ ε > (0:ℝ), ∀ r, |r| < ε → ∀ y, LocalRoot g δ (y,r) := by
  let P := fun r y : ℝ => LocalRoot g δ (y,r)
  have he (y : ℝ) : ∀ᶠ z : ℝ × ℝ in 𝓝 (0,y), P z.1 z.2 := by
    obtain ⟨s,hs,hs0,hs',_⟩ := implicit_slope g (y,0) 0 (h.analytic y) (h.zero y) (h.trans y)
    have hh : ∀ᶠ t in 𝓝 (y,(0:ℝ)), |s t| < δ ∧ g (t,s t) = 0 :=
      (hs.continuousAt.abs.eventually (gt_mem_nhds (by simpa [hs0] using hd))).and hs'
    have ht := hs.eventually_analyticAt.and hh.eventually_nhds
    exact ((continuous_swap.tendsto ((0:ℝ),y)).eventually ht).mono
      fun _ hz => ⟨s,hz.1,hz.2⟩
  have ha : ∀ᶠ r in 𝓝 (0:ℝ), ∀ y ∈ Icc 0 T, P r y :=
    isCompact_Icc.eventually_forall_of_forall_eventually fun y _ => he y
  obtain ⟨ε,hε,hε'⟩ := Metric.eventually_nhds_iff.mp ha
  refine ⟨ε,hε,fun r hr y => ?_⟩
  obtain ⟨n,hn,_⟩ := existsUnique_add_zsmul_mem_Ico h.period y 0
  rw [zero_add] at hn
  exact LocalRoot.shift h n (hε' (by simpa using hr) _ (Ico_subset_Icc_self hn))

/-- Analytic shooting with one common interval for all phases, of both signs. -/
theorem InitialMap.solve (h : InitialMap T g) {D : ℝ} (hD : 0 < D) :
    ∃ ε > (0:ℝ), ε ≤ D ∧ ∃ p : ℝ × ℝ → ℝ, (∀ y, p (y,0) = 0) ∧
      ∀ y r, |r| < ε → AnalyticAt ℝ p (y,r) ∧ |p (y,r)| < D ∧
        g ((y,r),p (y,r)) = 0 ∧ p (y+T,r) = p (y,r) := by
  obtain ⟨δ,hδ,hu⟩ := h.unique
  obtain ⟨ε,hε,he⟩ := h.local_uniform (lt_min hδ hD)
  let η := min ε (min δ D)
  have hη : 0 < η := lt_min hε (lt_min hδ hD)
  have hall (z : ℝ × ℝ) : ∃ a : ℝ, |z.2| < η → |a| < min δ D ∧ g (z,a) = 0 := by
    by_cases hz : |z.2| < η
    · obtain ⟨s,_,hs⟩ := he z.2 (lt_min_iff.mp hz).1 z.1
      exact ⟨s z,fun _ => hs.self_of_nhds⟩
    · exact ⟨0,fun hh => (hz hh).elim⟩
  choose p hp using hall
  refine ⟨η,hη,(min_le_right _ _).trans (min_le_right _ _),p,?_,?_⟩
  · intro y
    have hz : |(0:ℝ)| < η := by simpa using hη
    have h0 : |(0:ℝ)| < δ := by simpa using hδ
    exact hu y 0 _ 0 h0 (lt_min_iff.mp (hp (y,0) hz).1).1 h0 (hp (y,0) hz).2 (h.zero y)
  · intro y r hr
    obtain ⟨h₁,h₂⟩ := hp (y,r) hr
    refine ⟨?_,(lt_min_iff.mp h₁).2,h₂,?_⟩
    · obtain ⟨s,hs,hs'⟩ := he r (lt_min_iff.mp hr).1 y
      apply hs.congr
      have ht : ∀ᶠ t : ℝ × ℝ in 𝓝 (y,r), |t.2| < η :=
        continuous_snd.continuousAt.abs.eventually (gt_mem_nhds hr)
      filter_upwards [ht,hs'] with t h₃ h₄
      exact hu t.1 t.2 _ _ (lt_min_iff.mp (lt_min_iff.mp h₃).2).1
        (lt_min_iff.mp h₄.1).1 (lt_min_iff.mp (hp t h₃).1).1 h₄.2 (hp t h₃).2
    · obtain ⟨h₃,h₄⟩ := hp (y+T,r) hr
      rw [h.per] at h₄
      exact hu y r _ _ (lt_min_iff.mp (lt_min_iff.mp hr).2).1
        (lt_min_iff.mp h₃).1 (lt_min_iff.mp h₁).1 h₄ h₂

end PrimePeriod.Rigidity
