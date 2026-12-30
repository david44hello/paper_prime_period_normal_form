-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Mathlib
public import PrimePeriod.ConvergeLift

@[expose] public section
noncomputable section

namespace PrimePeriod.Converge
open Set Metric Filter Topology
open scoped NNReal


/-! Vanishing of the state derivative is checked on the two real constant
directions. Locality and complex linearity then handle arbitrary Wiener data. -/

def coords (b s u p : ℝ) : Vars := ![b,s,u,p]

structure ScalarFlat (f : Scalar) (b : ℝ) : Prop where
  zero : ∀ y, f (y,coords b 0 0 0) = 0
  disp : ∀ y, HasDerivAt (fun u => f (y,coords b 0 u 0)) 0 0
  mom : ∀ y, HasDerivAt (fun p => f (y,coords b 0 0 p)) 0 0

variable {ρ R b : ℝ} {f : Scalar} {N : Arguments → B}

lemma slot_eq (hρ : 0 < ρ) (q : Arguments) (y : ℝ) :
    (fun i => evaluator ρ y (slots i q)) =
    ![q.1,q.2.1,evaluator ρ y q.2.2.1,evaluator ρ y q.2.2.2] := by
  funext i
  fin_cases i
  · change evaluator ρ y (q.1 • unitMode) = q.1
    rw [map_smul, eval_unit hρ, smul_eq_mul, mul_one]
  · change evaluator ρ y (q.2.1 • unitMode) = q.2.1
    rw [map_smul, eval_unit hρ, smul_eq_mul, mul_one]
  · rfl
  rfl

lemma at_coords (hρ : 0 < ρ) {y s u p : ℝ} {w : State}
    (hu : evaluator ρ y w.1 = (u : ℂ)) (hp : evaluator ρ y w.2 = (p : ℂ)) :
    AtPhase ρ y (b,s,w) (coords b s u p) := by
  change (∀ i, (fun i => evaluator ρ y (slots i ((b:ℂ),s,w))) i = _)
  rw [slot_eq hρ]
  intro i
  fin_cases i <;> simp [coords, hu, hp]

abbrev ray (b : ℝ) (v : State) (z : ℂ) : Arguments := (b,0,z • v)

lemma ray_small (hb : |b| < R) (v : State) : ∀ᶠ z in 𝓝 (0 : ℂ), ‖ray b v z‖ < R := by
  have hc : Continuous (ray b v) := by unfold ray; fun_prop
  exact hc.norm.continuousAt.eventually (gt_mem_nhds (by
    simpa [ray, Prod.norm_def] using hb : ‖ray b v 0‖ < R))

lemma ray_deriv (hρ : 0 < ρ) (hb : |b| < R)
    (h : Lifted ρ R f N) (y : ℝ) {v : State} (u p : ℝ)
    (hu : evaluator ρ y v.1 = (u:ℂ)) (hp : evaluator ρ y v.2 = (p:ℂ))
    (hf : HasDerivAt (fun a => f (y, coords b 0 (a*u) (a*p))) 0 0)
    {d : ℂ} (hd : HasDerivAt (fun z => evaluator ρ y (N (ray b v z))) d 0) : d = 0 := by
  have he : (fun a : ℝ => evaluator ρ y (N (ray b v a))) =ᶠ[𝓝 0]
      (fun a : ℝ => (f (y,coords b 0 (a*u) (a*p)) : ℂ)) := by
    have hc : Tendsto Complex.ofReal (𝓝 0) (𝓝 (0 : ℂ)) := by
      simpa using Complex.continuous_ofReal.tendsto 0
    filter_upwards [hc.eventually (ray_small hb v)] with a ha
    refine h.real_eval _ ha y _ ?_
    have hh := at_coords (b := b) (s := 0) (u := a*u) (p := a*p) (y := y)
      (w := (a : ℂ) • v) hρ (by simp [hu]) (by simp [hp])
    simpa [ray] using hh
  have he' : HasDerivAt (fun a : ℝ => evaluator ρ y (N (ray b v a))) d 0 := by
    apply HasDerivAt.comp_ofReal (e := fun z => evaluator ρ y (N (ray b v z)))
    simpa using hd
  simpa using he'.unique (hf.ofReal_comp.congr_of_eventuallyEq he)

lemma Lifted.flat (h : Lifted ρ R f N) (hρ : 0 < ρ) (hb : |b| < R)
    (ha : AnalyticAt ℂ N (b,0,0)) (hf : ScalarFlat f b) :
    N (b,0,0) = 0 ∧ HasFDerivAt (fun w => N (b,0,w)) (0 : State →L[ℂ] B) 0 := by
  constructor
  · refine eval_ext hρ fun y => ?_
    have hz := h.real_eval ((b:ℂ),((0:ℝ):ℂ),(0:State)) (by simpa [Prod.norm_def] using hb)
      y _ (at_coords (u := 0) (p := 0) hρ (by simp) (by simp))
    simpa [hf.zero] using hz
  let g := fun w => N (b,0,w)
  have hg : AnalyticAt ℂ g (0 : State) :=
    ha.comp (f := fun w => ((b:ℂ),0,w)) (analyticAt_const.prod (analyticAt_const.prod analyticAt_id))
  let D := fderiv ℂ g 0
  have hd (w : State) (y : ℝ) :
      HasDerivAt (fun z => evaluator ρ y (N (ray b w z))) (evaluator ρ y (D w)) 0 := by
    have hx : HasDerivAt (fun z : ℂ => z • w) w 0 := by
      simpa using (hasDerivAt_id' (0:ℂ)).smul_const w
    have hh := hg.differentiableAt.hasFDerivAt.comp_hasDerivAt_of_eq (0:ℂ) hx (by simp)
    exact (evaluator ρ y).hasFDerivAt.comp_hasDerivAt 0 hh
  suffices he : D = 0 by rw [← he]; exact hg.differentiableAt.hasFDerivAt
  apply ContinuousLinearMap.ext
  intro w
  apply eval_ext hρ
  intro y
  let u : State := (unitMode, 0)
  let p : State := (0, unitMode)
  have hu := ray_deriv hρ hb h y (v := u) 1 0 (by simp [u, eval_unit hρ])
    (by simp [u]) (by simpa using hf.disp y) (hd u y)
  have hp := ray_deriv hρ hb h y (v := p) 0 1 (by simp [p])
    (by simp [p, eval_unit hρ]) (by simpa using hf.mom y) (hd p y)
  let v := evaluator ρ y w.1 • u + evaluator ρ y w.2 • p
  have eq : (fun z => evaluator ρ y (N (ray b w z))) =ᶠ[𝓝 (0:ℂ)]
      (fun z => evaluator ρ y (N (ray b v z))) := by
    filter_upwards [ray_small hb w, ray_small hb v] with z hw hv
    apply h.locality _ _ hw hv
    exact congrFun (by
      rw [slot_eq hρ, slot_eq hρ]
      simp [v,u,p,eval_unit hρ])
  have he := (hd w y).unique ((hd v y).congr_of_eventuallyEq eq)
  change evaluator ρ y (D w) = evaluator ρ y 0
  rw [he]
  simp [v, hu, hp]

end PrimePeriod.Converge
