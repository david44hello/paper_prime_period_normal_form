-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Mathlib
public import PrimePeriod.ConvergeEdgeDeriv

@[expose] public section
noncomputable section

namespace PrimePeriod.Converge
open Set Metric Filter Topology
open scoped NNReal


/-! Periodic scalar equations. For inputs outside the specified edge
neighborhood the functions are extended by a choice that preserves periodicity.
All identities used in the proof are local at the zero section. -/

def PeriodicAt (L : Edge) (a : ℝ) : Prop :=
  ∀ᶠ q : ℝ × ℝ × ℝ in 𝓝 (0,0,a),
    Function.Periodic (fun y => L y q.1 q.2.1 q.2.2) period

variable {L : Edge} {a lam : ℝ} {I : Set ℝ}

/-- This is the periodicity clause of CircleDomain at a. -/
theorem periodicAt_of_domain {V : Set ℝ} {r : ℝ} (hV : V ∈ 𝓝 a) (hr : 0 < r)
    (h : ∀ t ∈ V, ∀ d z : ℝ, |d| < r → |z| < r →
      Function.Periodic (fun y => L y d z t) period) : PeriodicAt L a := by
  have he : ∀ᶠ d : ℝ in 𝓝 0, |d| < r := by simpa [mem_ball_zero_iff] using
    (show ∀ᶠ d : ℝ in 𝓝 0, d ∈ ball 0 r from ball_mem_nhds _ hr)
  have hd : ContinuousAt (fun q : ℝ × ℝ × ℝ => q.1) (0,0,a) := by fun_prop
  have hz : ContinuousAt (fun q : ℝ × ℝ × ℝ => q.2.1) (0,0,a) := by fun_prop
  have ht : ContinuousAt (fun q : ℝ × ℝ × ℝ => q.2.2) (0,0,a) := by fun_prop
  filter_upwards [hd.eventually he,hz.eventually he,ht.preimage_mem_nhds hV] with q h₁ h₂ h₃
  exact h _ h₃ _ _ h₁ h₂

def rawP (L : Edge) (lam a : ℝ) (q : Point × ℝ) :=
  momentumAt L lam q.1.1 (a+q.1.2 0) (q.1.2 1) (q.1.2 2) q.2

def rawG (L : Edge) (lam a : ℝ) (q : Point × ℝ) :=
  forceAt L lam q.1.1 (a+q.1.2 0) (q.1.2 1) (q.1.2 2) q.2

def closePhase (A : Point × ℝ → ℝ) (q : Point × ℝ) :=
  circleFix (fun y => A ((y,q.1.2),q.2)) q.1.1

lemma closePhase_per (A : Point × ℝ → ℝ) (x : Vars) (d : ℝ) :
    Function.Periodic (fun y => closePhase A ((y,x),d)) period :=
  circleFix_periodic (fun y => A ((y,x),d))

lemma closePhase_eq (h : PeriodicAt L a) (lam : ℝ) :
    ∀ᶠ q : Vars × ℝ in 𝓝 0, ∀ y : ℝ,
      closePhase (rawP L lam a) ((y,q.1),q.2) = rawP L lam a ((y,q.1),q.2) ∧
      closePhase (rawG L lam a) ((y,q.1),q.2) = rawG L lam a ((y,q.1),q.2) := by
  let A := {q : ℝ × ℝ × ℝ | Function.Periodic (fun y => L y q.1 q.2.1 q.2.2) period}
  let arg := fun q : Vars × ℝ => (q.2,q.1 1 * Real.exp (lam * q.1 2),a+q.1 0)
  have hc : Continuous arg := by unfold arg; fun_prop
  have ht : Tendsto arg (𝓝 0) (𝓝 (0,0,a)) := by simpa [arg] using hc.tendsto 0
  have hi : interior A ∈ 𝓝 (0,0,a) := interior_mem_nhds.mpr h
  filter_upwards [show arg ⁻¹' interior A ∈ 𝓝 (0:Vars×ℝ) from ht hi] with q hq
  change arg q ∈ interior A at hq
  have hd : ContinuousAt (fun d => arg (q.1,d)) q.2 :=
    hc.continuousAt.comp (continuousAt_const.prodMk_nhds continuousAt_id)
  have hu : ContinuousAt (fun u => (q.2,q.1 1 * Real.exp (lam*u),a+q.1 0)) (q.1 2) := by fun_prop
  have hP : Function.Periodic (fun y => rawP L lam a ((y,q.1),q.2)) period := by
    intro y
    have he : cost L lam (y+period) (a+q.1 0) (q.1 1) (q.1 2) =ᶠ[𝓝 q.2]
        cost L lam y (a+q.1 0) (q.1 1) (q.1 2) := by
      filter_upwards [hd.preimage_mem_nhds (mem_interior_iff_mem_nhds.mp hq)] with d hh
      dsimp only [cost]
      rw [add_right_comm y period]
      exact (show Function.Periodic (fun z => L z d (q.1 1 * Real.exp (lam * q.1 2)) (a+q.1 0)) period from hh) _
    exact congrArg Neg.neg he.deriv_eq
  have hG : Function.Periodic (fun y => rawG L lam a ((y,q.1),q.2)) period := by
    intro y
    have he : (fun u => cost L lam (y+period) (a+q.1 0) (q.1 1) u q.2) =ᶠ[𝓝 (q.1 2)]
        (fun u => cost L lam y (a+q.1 0) (q.1 1) u q.2) := by
      filter_upwards [hu.preimage_mem_nhds (mem_interior_iff_mem_nhds.mp hq)] with u hh
      dsimp only [cost]
      rw [add_right_comm y period]
      exact (show Function.Periodic (fun z => L z q.2 (q.1 1 * Real.exp (lam*u)) (a+q.1 0)) period from hh) _
    exact congrArg Neg.neg he.deriv_eq
  intro y
  exact ⟨congrFun (circleFix_of_periodic hP) y, congrFun (circleFix_of_periodic hG) y⟩

lemma close_local (h : PeriodicAt L a) (lam y : ℝ) :
    closePhase (rawP L lam a) =ᶠ[𝓝 ((y,(0:Vars)),0)] rawP L lam a ∧
    closePhase (rawG L lam a) =ᶠ[𝓝 ((y,(0:Vars)),0)] rawG L lam a := by
  have ht : Tendsto (fun q : Point × ℝ => (q.1.2,q.2)) (𝓝 ((y,0),0)) (𝓝 0) :=
    (show Continuous (fun q : Point × ℝ => (q.1.2,q.2)) by fun_prop).tendsto _
  exact ⟨(ht.eventually (closePhase_eq h lam)).mono fun q hq => (hq q.1.1).1,
    (ht.eventually (closePhase_eq h lam)).mono fun q hq => (hq q.1.1).2⟩

lemma raw_analytic (h : Admissible L I) (ha : a ∈ I) (lam y : ℝ) :
    AnalyticAt ℝ (rawP L lam a) ((y,0),0) ∧ AnalyticAt ℝ (rawG L lam a) ((y,0),0) := by
  have hp (i : Fin 4) : AnalyticAt ℝ (fun q : Point × ℝ => q.1.2 i) ((y,0),0) :=
    (ContinuousLinearMap.proj i : Vars →L[ℝ] ℝ).analyticAt _ |>.comp (analyticAt_snd.comp analyticAt_fst)
  exact partials_analytic (lam := lam) (by simpa using (h a ha y).1)
    (analyticAt_fst.comp analyticAt_fst) (analyticAt_const.fun_add (hp 0)) (hp 1) (hp 2) analyticAt_snd

def equation (L : Edge) (lam a : ℝ) (q : Point × ℝ) :=
  closePhase (rawP L lam a) q - q.1.2 3

def increment (L : Edge) (lam a : ℝ) (q : Point) :=
  nearest (fun d => equation L lam a (q,d))

def beta (L : Edge) (lam a : ℝ) (q : Point) :=
  deriv (fun p => increment L lam a (q.1,coords (q.2 0) 0 0 p)) 0

def first (L : Edge) (lam a : ℝ) (q : Point) :=
  increment L lam a q - beta L lam a q * q.2 3

def second (L : Edge) (lam a : ℝ) (q : Point) :=
  closePhase (rawG L lam a) (q,increment L lam a q)

lemma increment_per (L : Edge) (lam a : ℝ) (x : Vars) :
    Function.Periodic (fun y => increment L lam a (y,x)) period := by
  intro y
  apply congrArg nearest
  funext d
  exact congrArg (· - x 3) (closePhase_per (rawP L lam a) x d y)

lemma increment_zero (h : Admissible L I) (ha : a ∈ I) (hp : PeriodicAt L a) (lam y : ℝ) :
    increment L lam a (y,0) = 0 := by
  apply nearest_zero
  rw [equation, (close_local hp lam y).1.eq_of_nhds]
  simpa [rawP] using Admissible_momentum h ha lam y 0

lemma local_increment (h : Admissible L I) (ha : a ∈ I) (hp : PeriodicAt L a) (lam y : ℝ) :
    AnalyticAt ℝ (increment L lam a) (y,0) ∧
    ∀ᶠ q in 𝓝 (y, (0:Vars)), rawP L lam a (q,increment L lam a q) = q.2 3 := by
  have hc := (close_local hp lam y).1
  have he : AnalyticAt ℝ (equation L lam a) ((y,0),0) :=
    ((analyticAt_congr hc).mpr (raw_analytic h ha lam y).1).fun_sub
      (((ContinuousLinearMap.proj 3 : Vars →L[ℝ] ℝ).analyticAt _).comp
        (analyticAt_snd.comp analyticAt_fst))
  have h0 : equation L lam a ((y,0),0) = 0 := by
    rw [equation, hc.eq_of_nhds]
    simpa [rawP] using Admissible_momentum h ha lam y 0
  have hd : deriv (fun d => equation L lam a ((y,0),d)) 0 ≠ 0 := by
    have heq : (fun d => equation L lam a ((y,0),d)) =ᶠ[𝓝 0] (fun d => momentumAt L lam y a 0 0 d) := by
      have ht : ContinuousAt (fun d : ℝ => ((y,(0:Vars)),d)) 0 := by fun_prop
      filter_upwards [ht.eventually hc] with d hh
      rw [equation, hh]
      simp [rawP]
    rw [heq.deriv_eq, momentum_deriv]
    exact (Admissible_curvature h ha y).ne'
  obtain ⟨hi,hs⟩ := analytic_nearest he h0 hd
  have ht : Tendsto (fun q => (q,increment L lam a q)) (𝓝 (y,0)) (𝓝 ((y,0),0)) :=
    tendsto_id.prodMk_nhds (by simpa only [increment_zero h ha hp] using
      (show ContinuousAt (increment L lam a) (y,0) from hi.continuousAt).tendsto)
  refine ⟨hi, ?_⟩
  filter_upwards [hs, ht.eventually hc] with q hq hh
  change equation L lam a (q,increment L lam a q) = 0 at hq
  rw [equation, hh, sub_eq_zero] at hq
  exact hq

end PrimePeriod.Converge
