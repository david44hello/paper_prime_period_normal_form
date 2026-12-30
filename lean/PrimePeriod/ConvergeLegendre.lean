-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Mathlib
public import PrimePeriod.ConvergeChartLaws
public import PrimePeriod.ConvergeRealize

@[expose] public section
noncomputable section

namespace PrimePeriod.Converge
open Set Metric Filter Topology
open scoped NNReal


/-! End-to-end construction of the Wiener equation from the analytic edge.
Only local data in Admissible and the periodicity part of CircleDomain are
needed here. No formal series or rational-period hypotheses enter. -/

variable {L : Edge} {I : Set ℝ} {a b t : ℝ}

lemma partial_derivs (h : Admissible L I) (ht : t ∈ I) (lam y : ℝ) :
    HasDerivAt (momentumAt L lam y t 0 0) (curvature L y t) 0 ∧
    HasDerivAt (forceAt L lam y t 0 0) 0 0 := by
  have he := partials_analytic (Y := fun _ : ℝ => y) (T := fun _ => t)
    (S := fun _ => 0) (U := fun _ => 0) (D := fun d => d) (x := 0) (L := L) (lam := lam)
    (by simpa using (h t ht y).1) analyticAt_const analyticAt_const analyticAt_const
      analyticAt_const analyticAt_id
  constructor
  · rw [← momentum_deriv L lam y t]
    exact he.1.differentiableAt.hasDerivAt
  have hd := he.2.differentiableAt.hasDerivAt
  rw [force_deriv h ht lam y] at hd
  exact hd

def line (b : ℝ) (p : ℝ) := coords b 0 0 p

/-- Differentiate the inverse identity at zero momentum. This computes the
linear multiplier, and kills the remaining linear terms in F and G. -/
lemma slope_laws (h : Admissible L I) (ht : a+b ∈ I) (lam y : ℝ)
    (hd : AnalyticAt ℝ (increment L lam a) (y,line b 0))
    (hl : ∀ᶠ p in 𝓝 (0:ℝ),
      rawP L lam a ((y,line b p),increment L lam a (y,line b p)) = p ∧
      second L lam a (y,line b p) =
        rawG L lam a ((y,line b p),increment L lam a (y,line b p))) :
    curvature L y (a+b) * beta L lam a (y,line b 0) = 1 ∧
    HasDerivAt (fun p => first L lam a (y,line b p)) 0 0 ∧
    HasDerivAt (fun p => second L lam a (y,line b p)) 0 0 := by
  let D := fun p => increment L lam a (y,line b p)
  let B₀ := beta L lam a (y,line b 0)
  have hz : D 0 = 0 := (zero_line h ht lam y 0).1
  have ha : AnalyticAt ℝ D 0 :=
    hd.comp (f := fun p => (y,line b p)) (analyticAt_const.prod
      (coord_analytic analyticAt_const analyticAt_const analyticAt_const analyticAt_id))
  have hD : HasDerivAt D B₀ 0 := ha.differentiableAt.hasDerivAt
  obtain ⟨hP,hG⟩ := partial_derivs h ht lam y
  have he : (fun p => p) =ᶠ[𝓝 (0:ℝ)] momentumAt L lam y (a+b) 0 0 ∘ D :=
    hl.mono fun p hp => hp.1.symm
  have he' : (fun p => second L lam a (y,line b p)) =ᶠ[𝓝 (0:ℝ)]
      forceAt L lam y (a+b) 0 0 ∘ D := hl.mono fun p hp => hp.2
  refine ⟨(hP.comp_of_eq 0 hD hz.symm).unique ((hasDerivAt_id' 0).congr_of_eventuallyEq he.symm),
    ?_, ?_⟩
  · change HasDerivAt (fun p => D p - B₀ * p) 0 0
    have hh := hD.sub ((hasDerivAt_id' (0:ℝ)).const_mul B₀)
    rw [mul_one,sub_self] at hh
    exact hh
  simpa using (hG.comp_of_eq 0 hD hz.symm).congr_of_eventuallyEq he'

lemma all_slopes (h : Admissible L I) (ha : a ∈ I) (ho : IsOpen I)
    (hp : PeriodicAt L a) (lam : ℝ) :
    ∀ᶠ b in 𝓝 (0:ℝ), (∀ y, curvature L y (a+b) * beta L lam a (y,line b 0) = 1) ∧
      ScalarFlat (first L lam a) b ∧ ScalarFlat (second L lam a) b := by
  have hq := uniform_increment h ha hp lam
  have hc : Tendsto (fun b => line b 0) (𝓝 (0:ℝ)) (𝓝 0) := by
    have hh : ContinuousAt (fun b => line b 0) 0 :=
      coord_center continuousAt_id continuousAt_const continuousAt_const continuousAt_const
    have he : line 0 0 = 0 := coords_zero
    rw [← he]
    exact hh.tendsto
  have ht : Tendsto (fun b : ℝ => a+b) (𝓝 0) (𝓝 a) := by
    have ht := (continuous_const.add continuous_id :
      Continuous (fun b : ℝ => a+b)).tendsto 0
    change Tendsto (fun b : ℝ => a+b) (𝓝 0) (𝓝 (a+0)) at ht
    rw [add_zero] at ht
    exact ht
  filter_upwards [hc.eventually hq.eventually_nhds, ht.eventually (ho.eventually_mem ha)]
    with b hb hi
  have hsl (y : ℝ) := slope_laws h hi lam y (hb.self_of_nhds y).1
    (show ∀ᶠ p in 𝓝 (0:ℝ),
        rawP L lam a ((y,line b p),increment L lam a (y,line b p)) = p ∧
        second L lam a (y,line b p) =
          rawG L lam a ((y,line b p),increment L lam a (y,line b p)) from by
      have hc' : ContinuousAt (line b) 0 :=
        coord_center continuousAt_const continuousAt_const continuousAt_const continuousAt_id
      exact (hc'.eventually hb).mono fun p he => (he y).2)
  refine ⟨fun y => (hsl y).1, ⟨fun y => (zero_line h hi lam y 0).2.1,
    ?_, fun y => (hsl y).2.1⟩, ⟨fun y => (zero_line h hi lam y 0).2.2,
    ?_, fun y => (hsl y).2.2⟩⟩
  · intro y
    exact (hasDerivAt_const _ (0:ℝ)).congr_of_eventuallyEq
      (Eventually.of_forall fun u => (zero_line h hi lam y u).2.1)
  intro y
  exact (hasDerivAt_const _ (0:ℝ)).congr_of_eventuallyEq
    (Eventually.of_forall fun u => (zero_line h hi lam y u).2.2)

theorem scalar_chart (h : Admissible L I) (ha : a ∈ I) (ho : IsOpen I)
    (hp : PeriodicAt L a) (lam : ℝ) :
    ScalarChart L lam a (beta L lam a) (first L lam a) (second L lam a) := by
  have hsl := all_slopes h ha ho hp lam
  refine ⟨beta_germ h ha hp lam, first_germ h ha hp lam, second_germ h ha hp lam,
    hsl.mono fun _ hh => hh.2, ?_, ?_⟩
  · intro y
    have h₀ := hsl.self_of_nhds.1 y
    rw [add_zero, show line 0 0 = 0 from coords_zero] at h₀
    exact pos_of_mul_pos_right (h₀.symm ▸ one_pos : 0 < curvature L y a * beta L lam a (y,0))
      (Admissible_curvature h ha y).le
  have hc : ContinuousAt (fun x : Vars => x 0) 0 := continuousAt_apply _ _
  filter_upwards [uniform_increment h ha hp lam, hc.eventually hsl] with x hx hb y
  have e : beta L lam a (y,line (x 0) 0) * x 3 + first L lam a (y,x) =
      increment L lam a (y,x) := by
    change beta L lam a (y,x) * x 3 +
      (increment L lam a (y,x) - beta L lam a (y,x) * x 3) = _
    ring
  refine ⟨hb.1 y, ?_⟩
  rw [show coords (x 0) 0 0 0 = line (x 0) 0 from rfl, e]
  exact ⟨(hx y).2.1.symm, (hx y).2.2⟩

/-- The requested three analytic inputs, constructed directly from the given
real edge. Any sufficiently small positive Fourier weight is allowed. -/
theorem analytic_edge (h : Admissible L I) (ha : a ∈ I) (ho : IsOpen I)
    (hp : PeriodicAt L a) (lam : ℝ) :
    ∃ r > (0:ℝ), ∀ ρ : ℝ, ∀ hρ : 0 < ρ, ρ ≤ r →
      ∃ U R, Realized L lam a U ρ R (liftedM a hρ (liftScalar hρ (beta L lam a)))
        (liftedN a (liftScalar hρ (first L lam a)) (liftScalar hρ (second L lam a))) :=
  (scalar_chart h ha ho hp lam).realize

/-- A direct entry point for the existing Data structure. The type of
hdom is the definitional expansion of PrimePeriod.CircleDomain. Pass
data.base, data.openSet and data.domain. The resulting U can be kept
inside the prescribed real step interval. -/
theorem edge_of_domain (h : Admissible L I) (ho : IsOpen I)
    (hdom : ∀ t ∈ I, ∃ V ∈ 𝓝 t, ∃ R > 0, ∀ u ∈ V, ∀ d z : ℝ, |d| < R → |z| < R →
      Function.Periodic (fun y ↦ L y d z u) (2*Real.pi) ∧
      ∀ y : ℝ, AnalyticAt ℝ (edgeMap L) (y,d,z,u))
    (ha : a ∈ I) (lam : ℝ) :
    ∃ r > (0:ℝ), ∀ ρ : ℝ, 0 < ρ → ρ ≤ r →
      ∃ (U : Set ℂ) (R : ℝ) (M : Multiplier) (F : Nonlinearity),
        Complex.ofReal ⁻¹' U ⊆ I ∧ IsOpen U ∧ (a:ℂ) ∈ U ∧
        (∃ m μ H, EdgeBounds U M F m μ H R) ∧ TaylorRule U F (taylorJet F) ∧
        Evaluation.EdgeRealization L (curvature L) lam ρ R (Complex.ofReal ⁻¹' U) M F := by
  obtain ⟨V,hV,d,hd,hper⟩ := hdom a ha
  have hp := periodicAt_of_domain (L := L) hV hd
    (fun u hu x z hx hz => (hper u hu x z hx hz).1)
  obtain ⟨r,hr,he⟩ := (scalar_chart h ha ho hp lam).realizeWithin
    (ho.preimage Complex.continuous_re) (show (a:ℂ) ∈ Complex.re ⁻¹' I from ha)
  refine ⟨r,hr,?_⟩
  intro ρ hρ hs
  obtain ⟨U,R,hsub,hU,h₀,hB,hJ,hE⟩ := he ρ hρ hs
  exact ⟨U,R,_,_,fun _ ht => hsub ht,hU,h₀,hB,hJ,hE⟩

end PrimePeriod.Converge
