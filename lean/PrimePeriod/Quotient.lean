-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import PrimePeriod.Divide
@[expose] public section
noncomputable section
open Set Filter Topology Finset
namespace PrimePeriod

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

def quotient (f : ℝ × E → ℝ) (z : ℝ × E) : ℝ :=
  if z.1 = 0 then deriv (fun d ↦ f (d,z.2)) 0 else f z / z.1

omit [NormedAddCommGroup E] [NormedSpace ℝ E] in
theorem quotient_mul {f : ℝ × E → ℝ} (z : ℝ × E) (hz : f (0,z.2) = 0) :
    z.1 * quotient f z = f z := by
  rcases z with ⟨d,y⟩
  change f (0,y) = 0 at hz
  by_cases hd : d = 0
  · subst d
    simp [hz]
  · simp only [quotient, hd, ite_false]
    field_simp

private theorem analyticAt_pair_const (y : E) :
    AnalyticAt ℝ (fun d : ℝ ↦ (d,y)) 0 := by
  have h₁ : AnalyticAt ℝ
      ((ContinuousLinearMap.id ℝ ℝ).prod (0 : ℝ →L[ℝ] E)) 0 := by
    apply ContinuousLinearMap.analyticAt
  have h₂ : AnalyticAt ℝ (fun _ : ℝ ↦ ((0 : ℝ),y)) 0 :=
    analyticAt_const
  have h := h₁.add h₂
  change AnalyticAt ℝ (fun d : ℝ ↦ (d + 0, (0 : E) + y)) 0 at h
  simpa only [add_zero, zero_add] using h

private theorem analyticAt_slice {g : ℝ × E → ℝ} {y : E}
    (hg : AnalyticAt ℝ g (0,y)) :
    AnalyticAt ℝ (fun d : ℝ ↦ g (d,y)) 0 := by
  exact hg.comp (f := fun d : ℝ ↦ (d,y)) (analyticAt_pair_const y)

private theorem hasDerivAt_coord_mul_zero {u : ℝ → ℝ}
    (hu : AnalyticAt ℝ u 0) :
    HasDerivAt (fun d ↦ d * u d) (u 0) 0 := by
  have hi : HasDerivAt (fun d : ℝ ↦ d) 1 0 := hasDerivAt_id _
  have h := hi.mul hu.differentiableAt.hasDerivAt
  simp only [one_mul, zero_mul, add_zero] at h
  exact h

theorem quotient_analytic {f : ℝ × E → ℝ} {x : E}
    (hf : AnalyticAt ℝ f (0,x)) (hz : ∀ᶠ y in 𝓝 x, f (0,y) = 0) :
    AnalyticAt ℝ (quotient f) (0,x) := by
  obtain ⟨g, hg, hfg⟩ := analyticAt_div_fst hf hz
  apply hg.congr
  filter_upwards [hg.eventually_analyticAt, hfg.eventually_nhds] with z hgz hloc
  rcases z with ⟨d,y⟩
  by_cases hd : d = 0
  · subst d
    have ht : Tendsto (fun t : ℝ ↦ (t,y)) (𝓝 0) (𝓝 (0,y)) :=
      (analyticAt_pair_const y).continuousAt.tendsto
    have heq : (fun t : ℝ ↦ f (t,y)) =ᶠ[𝓝 0] (fun t ↦ t * g (t,y)) := by
      filter_upwards [ht.eventually hloc] with t ht'
      exact ht'
    have hprod := hasDerivAt_coord_mul_zero (analyticAt_slice hgz)
    simp only [quotient, eq_self, ite_true]
    exact (hprod.congr_of_eventuallyEq heq).deriv.symm
  · have he : f (d,y) = d * g (d,y) := hloc.self_of_nhds
    simp only [quotient, hd, ite_false]
    apply (eq_div_iff hd).2
    exact (mul_comm _ _).trans he.symm

theorem quotient_twice_zero {f : ℝ × E → ℝ} {x : E}
    (hf : AnalyticAt ℝ f (0,x)) (hz : ∀ᶠ y in 𝓝 x, f (0,y) = 0) :
    quotient (quotient f) (0,x) = iteratedDeriv 2 (fun d ↦ f (d,x)) 0 / 2 := by
  let q : ℝ → ℝ := fun d ↦ quotient f (d,x)
  have hq : AnalyticAt ℝ q 0 := analyticAt_slice (quotient_analytic hf hz)
  have heq : (fun d : ℝ ↦ f (d,x)) = (fun d ↦ d * q d) := by
    funext d
    exact (quotient_mul (f := f) (d,x) hz.self_of_nhds).symm
  have hder : deriv (fun d : ℝ ↦ f (d,x)) =ᶠ[𝓝 0]
      (fun d ↦ q d + d * deriv q d) := by
    rw [heq]
    filter_upwards [hq.eventually_analyticAt] with d hd
    have hi : HasDerivAt (fun t : ℝ ↦ t) 1 d := hasDerivAt_id _
    have h := deriv_mul hi.differentiableAt hd.differentiableAt
    simp only [hi.deriv, one_mul] at h
    exact h
  have hsecond : HasDerivAt (deriv (fun d : ℝ ↦ f (d,x)))
      (deriv q 0 + deriv q 0) 0 := by
    have hp := hasDerivAt_coord_mul_zero hq.deriv
    exact (hq.differentiableAt.hasDerivAt.add hp).congr_of_eventuallyEq hder
  simp only [quotient, eq_self, ite_true]
  change deriv q 0 = iteratedDeriv (1 + 1) (fun d ↦ f (d,x)) 0 / 2
  rw [iteratedDeriv_succ, iteratedDeriv_one, hsecond.deriv]
  ring

end PrimePeriod
