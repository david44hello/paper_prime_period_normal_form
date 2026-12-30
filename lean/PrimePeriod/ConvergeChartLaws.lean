-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Mathlib
public import PrimePeriod.ConvergeCanonical

@[expose] public section
noncomputable section

namespace PrimePeriod.Converge
open Set Metric Filter Topology
open scoped NNReal


/-! Joint real analytic germs on the whole phase circle. -/

variable {L : Edge} {a t : ℝ} {I : Set ℝ}

lemma coord_analytic {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {x : E} {f g h k : E → ℝ} (hf : AnalyticAt ℝ f x) (hg : AnalyticAt ℝ g x)
    (hh : AnalyticAt ℝ h x) (hk : AnalyticAt ℝ k x) :
    AnalyticAt ℝ (fun y => coords (f y) (g y) (h y) (k y)) x := by
  apply analyticAt_pi_iff.mpr
  intro i
  fin_cases i
  · exact hf
  · exact hg
  · exact hh
  exact hk

lemma coord_center {Q : Type*} [TopologicalSpace Q] {q : Q}
    {b s u p : Q → ℝ} (hb : ContinuousAt b q) (hs : ContinuousAt s q)
    (hu : ContinuousAt u q) (hp : ContinuousAt p q) :
    ContinuousAt (fun x => coords (b x) (s x) (u x) (p x)) q := by
  apply continuousAt_pi.mpr
  intro i
  fin_cases i
  · exact hb
  · exact hs
  · exact hu
  exact hp

lemma beta_per (L : Edge) (lam a : ℝ) (x : Vars) :
    Function.Periodic (fun y => beta L lam a (y,x)) period := by
  intro y
  exact congrArg (fun f : ℝ → ℝ => deriv f 0) (funext fun p =>
    increment_per L lam a (coords (x 0) 0 0 p) y)

lemma beta_germ (h : Admissible L I) (ha : a ∈ I) (hp : PeriodicAt L a) (lam : ℝ) :
    PeriodicGerm (beta L lam a) := by
  refine ⟨?_, beta_per _ _ _⟩
  intro y
  let Q := fun q : Point × ℝ => (q.1.1, coords (q.1.2 0) 0 0 q.2)
  have hQ : AnalyticAt ℝ Q ((y,0),0) :=
    (analyticAt_fst.comp analyticAt_fst).prod
      (coord_analytic (((ContinuousLinearMap.proj 0 : Vars →L[ℝ] ℝ).analyticAt _).comp
        (analyticAt_snd.comp analyticAt_fst)) analyticAt_const analyticAt_const analyticAt_snd)
  have he : Q ((y,0),0) = (y,0) := by simp [Q,coords_zero]
  exact partial_analytic (H := increment L lam a ∘ Q)
    ((local_increment h ha hp lam y).1.comp_of_eq hQ he)

lemma first_germ (h : Admissible L I) (ha : a ∈ I) (hp : PeriodicAt L a) (lam : ℝ) :
    PeriodicGerm (first L lam a) := by
  constructor
  · intro y
    exact (local_increment h ha hp lam y).1.fun_sub
      (((beta_germ h ha hp lam).analytic y).fun_mul
        (((ContinuousLinearMap.proj 3 : Vars →L[ℝ] ℝ).analyticAt _).comp analyticAt_snd))
  intro x y
  change increment L lam a (y+period,x) - beta L lam a (y+period,x) * x 3 = _
  rw [show increment L lam a (y+period,x) = increment L lam a (y,x) from increment_per L lam a x y,
    show beta L lam a (y+period,x) = beta L lam a (y,x) from beta_per L lam a x y]
  rfl

lemma second_germ (h : Admissible L I) (ha : a ∈ I) (hp : PeriodicAt L a) (lam : ℝ) :
    PeriodicGerm (second L lam a) := by
  constructor
  · intro y
    have hg := (analyticAt_congr (close_local hp lam y).2).mpr (raw_analytic h ha lam y).2
    exact hg.comp_of_eq (analyticAt_id.prod (local_increment h ha hp lam y).1)
      (by simp [increment_zero h ha hp])
  intro x y
  change closePhase (rawG L lam a) ((y+period,x),increment L lam a (y+period,x)) = _
  rw [show increment L lam a (y+period,x) = increment L lam a (y,x) from increment_per L lam a x y]
  exact closePhase_per (rawG L lam a) x _ y

lemma periodic_analyticAt {f : Scalar}
    (hp : ∀ x, Function.Periodic (fun y => f (y,x)) period) (x : Vars) :
    Function.Periodic (fun y => AnalyticAt ℝ f (y,x)) period := by
  intro y
  apply propext
  constructor
  · intro h
    have he : f ∘ (fun q : Point => (q.1+period,q.2)) = f := funext fun q => hp q.2 q.1
    rw [← he]
    exact h.comp (f := fun q : Point => (q.1+period,q.2)) ((analyticAt_fst.fun_add analyticAt_const).prod analyticAt_snd)
  intro h
  have he : f ∘ (fun q : Point => (q.1-period,q.2)) = f := by
    funext q
    exact (hp q.2).sub_eq _
  rw [← he]
  exact h.comp_of_eq ((analyticAt_fst.fun_sub analyticAt_const).prod analyticAt_snd)
    (by simp)

theorem uniform_increment (h : Admissible L I) (ha : a ∈ I) (hp : PeriodicAt L a)
    (lam : ℝ) :
    ∀ᶠ x : Vars in 𝓝 0, ∀ y,
      AnalyticAt ℝ (increment L lam a) (y,x) ∧
      rawP L lam a ((y,x),increment L lam a (y,x)) = x 3 ∧
      second L lam a (y,x) = rawG L lam a ((y,x),increment L lam a (y,x)) := by
  let D := increment L lam a
  let P := rawP L lam a
  let G := rawG L lam a
  let A : Set (Vars × ℝ) := {q | ∀ y, closePhase P ((y,q.1),q.2) = P ((y,q.1),q.2) ∧
                                    closePhase G ((y,q.1),q.2) = G ((y,q.1),q.2)}
  have hA : A ∈ 𝓝 0 := closePhase_eq hp lam
  let Q := fun q : Point => AnalyticAt ℝ D q ∧ (q.2,D q) ∈ A ∧
    closePhase P (q,D q) = q.2 3
  have hq (y : ℝ) : ∀ᶠ q in 𝓝 (y,0), Q q := by
    obtain ⟨hd, he⟩ := local_increment h ha hp lam y
    have ht : Tendsto (fun q : Point => (q.2,D q)) (𝓝 (y,0)) (𝓝 0) := by
      have hz : D (y,0) = 0 := increment_zero h ha hp lam y
      have ht' : ContinuousAt (fun q : Point => (q.2,D q)) (y,0) :=
        continuousAt_snd.prodMk_nhds hd.continuousAt
      have hh := ht'.tendsto
      rw [hz] at hh
      exact hh
    filter_upwards [hd.eventually_analyticAt, he, show {q : Point | (q.2,D q) ∈ A} ∈ 𝓝 (y,0)
      from ht hA] with q h₁ h₂ h₃
    exact ⟨h₁,h₃,((h₃ q.1).1.trans h₂)⟩
  have hper (x : Vars) : Function.Periodic (fun y => Q (y,x)) period := by
    intro y
    have h₁ : AnalyticAt ℝ D (y+period,x) = AnalyticAt ℝ D (y,x) :=
      periodic_analyticAt (increment_per L lam a) x y
    have h₂ : D (y+period,x) = D (y,x) := increment_per L lam a x y
    have h₃ : closePhase P ((y+period,x),D (y,x)) = closePhase P ((y,x),D (y,x)) :=
      closePhase_per P x _ y
    dsimp only [Q]
    rw [h₁,h₂,h₃]
  filter_upwards [uniform_periodic hq hper] with x hx y
  obtain ⟨h₁,h₂,h₃⟩ := hx y
  exact ⟨h₁, (h₂ y).1.symm.trans h₃, (h₂ y).2⟩


/-- On s=p=0 the exact root is zero for every common displacement. -/
lemma zero_line (h : Admissible L I) {a b : ℝ} (ht : a+b ∈ I) (lam y u : ℝ) :
    increment L lam a (y,coords b 0 u 0) = 0 ∧
    first L lam a (y,coords b 0 u 0) = 0 ∧ second L lam a (y,coords b 0 u 0) = 0 := by
  let x := coords b 0 u 0
  have hp : (fun y => rawP L lam a ((y,x),0)) = 0 :=
    funext fun y => Admissible_momentum h ht lam y u
  have hg : (fun y => rawG L lam a ((y,x),0)) = 0 :=
    funext fun y => Admissible_force h ht lam y u
  have hc : circleFix 0 = 0 := circleFix_of_periodic (fun _ => rfl)
  have hi : increment L lam a (y,x) = 0 := by
    apply nearest_zero
    change circleFix (fun y => rawP L lam a ((y,x),0)) y - 0 = 0
    rw [hp, hc, sub_zero]; rfl
  refine ⟨hi, ?_, ?_⟩
  · change increment L lam a (y,x) - beta L lam a (y,x) * 0 = 0
    rw [hi,mul_zero,sub_zero]
  change circleFix (fun z => rawG L lam a ((z,x),increment L lam a (y,x))) y = 0
  rw [hi,hg,hc]
  rfl

end PrimePeriod.Converge
