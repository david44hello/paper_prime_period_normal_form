-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Mathlib
public import PrimePeriod.Action
public import PrimePeriod.ScaledLimits
public import PrimePeriod.PowerPart
public import PrimePeriod.PowerJet

@[expose] public section
noncomputable section
open Filter Topology Set
namespace PrimePeriod
open Passage Passage.ScaledLimits

namespace StageChange

/-! # Even-order vertex change

We fix the step t while computing the jets. The divided differences in d
give the original edge and its first derivative along the shifted point.
Joint division in (z,y) lets us evaluate the resulting quotients at the
changed phase and amplitude. The chain rule for the second argument then
gives the slope of the transformed edge. Openness of the step domain enters
only when turning the pointwise equalities into `Orders`. -/

attribute [local fun_prop] analyticAt_fst analyticAt_snd

section Division

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ℝ × E → ℝ} {w : E}

/-- First divided difference with its derivative value at the origin. -/
def diff (f : ℝ × E → ℝ) : ℝ × E → ℝ :=
  quotient (fun p => f p - f (0,p.2))

theorem diff_analytic (hf : AnalyticAt ℝ f (0,w)) :
    AnalyticAt ℝ (diff f) (0,w) := by
  have h : AnalyticAt ℝ (fun p : ℝ × E => f (0,p.2)) (0,w) :=
    hf.comp_of_eq (analyticAt_const.prod analyticAt_snd) rfl
  exact quotient_analytic (hf.sub h) (Eventually.of_forall fun x => sub_self _)

omit [NormedAddCommGroup E] [NormedSpace ℝ E] in
theorem split_first (f : ℝ × E → ℝ) (d : ℝ) (v : E) :
    f (d,v) = f (0,v) + d * diff f (d,v) := by
  have h : d * diff f (d,v) = f (d,v) - f (0,v) :=
    quotient_mul (f := fun p : ℝ × E => f p - f (0,p.2)) (d,v) (sub_self _)
  rw [h]
  ring

omit [NormedAddCommGroup E] [NormedSpace ℝ E] in
theorem diff_zero (f : ℝ × E → ℝ) (v : E) :
    diff f (0,v) = deriv (fun d => f (d,v)) 0 := by
  simp only [diff,quotient,ite_true,deriv_sub_const]

omit [NormedAddCommGroup E] [NormedSpace ℝ E] in
theorem split_second (f : ℝ × E → ℝ) (d : ℝ) (v : E) :
    f (d,v) = f (0,v) + d * deriv (fun u => f (u,v)) 0 + d^2 * diff (diff f) (d,v) := by
  rw [split_first f d v,split_first (diff f) d v,diff_zero]
  ring

theorem diff_twice (hf : AnalyticAt ℝ f (0,w)) :
    diff (diff f) (0,w) = iteratedDeriv 2 (fun d => f (d,w)) 0 / 2 := by
  let g := fun p : ℝ × E => f p - f (0,p.2)
  have hg : AnalyticAt ℝ g (0,w) :=
    hf.sub (hf.comp_of_eq (analyticAt_const.prod analyticAt_snd) rfl)
  have h := quotient_twice_zero hg (Eventually.of_forall fun x => sub_self _)
  have he : deriv (fun d => g (d,w)) = deriv (fun d => f (d,w)) :=
    funext fun _ => deriv_sub_const (f := fun d => f (d,w)) (f (0,w))
  rw [show (2:ℕ) = 1+1 by rfl,iteratedDeriv_succ',he,← iteratedDeriv_succ'] at h
  rw [diff_zero]
  simp only [quotient,ite_true] at h
  exact h

/-- The partial derivative in the first argument of an analytic function. -/
def velocity (f : ℝ × E → ℝ) (p : ℝ × E) :=
  deriv (fun d => f (d,p.2)) p.1

theorem velocity_analytic (hf : AnalyticAt ℝ f (0,w)) :
    AnalyticAt ℝ (velocity f) (0,w) := by
  have h : AnalyticAt ℝ (fun p : E × ℝ => f (p.2,p.1)) (w,0) :=
    hf.comp_of_eq (analyticAt_snd.prod analyticAt_fst) rfl
  exact (Taylor.analytic_last h).comp_of_eq (analyticAt_snd.prod analyticAt_fst) rfl

omit [NormedAddCommGroup E] [NormedSpace ℝ E] in
theorem diff_velocity (f : ℝ × E → ℝ) (w : E) :
    diff (velocity f) (0,w) = iteratedDeriv 2 (fun d => f (d,w)) 0 := by
  rw [diff_zero,show (2:ℕ) = 1+1 by rfl,iteratedDeriv_succ,iteratedDeriv_one]
  rfl

end Division

variable {L : Lagrangian} {t x μ A : ℝ} {j : ℕ}

def edge (L : Lagrangian) (t : ℝ) (p : ℝ × ℝ × ℝ) :=
  L p.2.2 p.1 p.2.1 t

theorem edge_analytic (hL : EdgeData L t) (x : ℝ) :
    AnalyticAt ℝ (edge L t) (0,0,x) := by
  have h : AnalyticAt ℝ
      (fun p : ℝ × ℝ × ℝ => (((p.2.2,t),p.2.1),p.1)) (0,0,x) := by fun_prop
  exact (hL.analytic x).comp_of_eq h rfl

def phaseAmp (μ x A : ℝ) (j : ℕ) (z : ℝ) : ℝ × ℝ :=
  (amp μ z (z^j * A), x + z^j * A)

theorem phaseAmp_zero (μ x A : ℝ) (hj : 0 < j) :
    phaseAmp μ x A j 0 = (0,x) := by simp [phaseAmp,amp,zero_pow hj.ne']

theorem phaseAmp_analytic (μ x A : ℝ) (j : ℕ) :
    AnalyticAt ℝ (phaseAmp μ x A j) 0 := by unfold phaseAmp amp; fun_prop

/-- A shifted phase and a unit factor in the amplitude preserve the leading coefficient. -/
theorem shifted_factor {f : ℝ × ℝ → ℝ} {n : ℕ}
    (hf : AnalyticAt ℝ f (0,x)) (hv : ∀ m < n, ∀ y, tcoef (fun z => f (z,y)) m = 0)
    (μ A : ℝ) (hj : 0 < j) :
    ∃ g : ℝ → ℝ, AnalyticAt ℝ g 0 ∧ g 0 = tcoef (fun z => f (z,x)) n ∧
      ∀ᶠ z : ℝ in 𝓝 0, f (phaseAmp μ x A j z) = z^n * g z := by
  have hvan : ∀ m < n, ∀ᶠ y in 𝓝 x, iteratedDeriv m (fun z => f (z,y)) 0 = 0 := by
    intro m hm
    filter_upwards with y
    have hfac : (m.factorial : ℝ) ≠ 0 := by exact_mod_cast (Nat.factorial_pos m).ne'
    exact (div_eq_zero_iff.mp (hv m hm y)).resolve_right hfac
  obtain ⟨ha,he,hval⟩ := divide_powers n hf hvan
  have hp := phaseAmp_analytic μ x A j
  have h0 := phaseAmp_zero μ x A hj
  have ht := hp.continuousAt.tendsto
  rw [h0] at ht
  let u := fun z : ℝ => Real.exp (μ * (z^j * A))
  have hu : AnalyticAt ℝ u 0 := by unfold u; fun_prop
  refine ⟨fun z => (u z)^n * stripZ f n (phaseAmp μ x A j z),
    (hu.pow _).mul (ha.comp_of_eq hp h0), ?_, ?_⟩
  · simp [u,zero_pow hj.ne',h0,hval,tcoef]
  · filter_upwards [ht.eventually he] with z hz
    rw [hz]
    change (z * u z)^n * _ = _
    rw [mul_pow,mul_assoc]

/-- The point in the original edge reached from d = 0. -/
def curve (μ x A B : ℝ) (j : ℕ) (z : ℝ) : ℝ × ℝ × ℝ :=
  (z^j * B, phaseAmp μ x A j z)

theorem curve_zero (μ x A B : ℝ) (hj : 0 < j) :
    curve μ x A B j 0 = (0,0,x) := by simp [curve,phaseAmp_zero μ x A hj,zero_pow hj.ne']

theorem curve_analytic (μ x A B : ℝ) (j : ℕ) :
    AnalyticAt ℝ (curve μ x A B j) 0 :=
  (show AnalyticAt ℝ (fun z : ℝ => z^j * B) 0 by fun_prop).prod (phaseAmp_analytic μ x A j)

theorem diagonal_factor (hL : EdgeData L t) (ho : Orders L t (2*j) j)
    (hj : 0 < j) (μ x A : ℝ) :
    ∃ g : ℝ → ℝ, AnalyticAt ℝ g 0 ∧ g 0 = coef L 0 (2*j) x t ∧
      ∀ᶠ z : ℝ in 𝓝 0, edge L t (0, phaseAmp μ x A j z) = z^(2*j) * g z := by
  rw [coef_diagonal]
  apply shifted_factor (f := fun w => edge L t (0,w)) (edge_analytic hL x).curry_right _ μ A hj
  intro m hm y
  change tcoef (fun z => L y 0 z t) m = 0
  rw [← coef_diagonal]
  exact (ho.diagonal m hm).self_of_nhds y

theorem linear_factor (hL : EdgeData L t) (ho : Orders L t (2*j) j)
    (hj : 0 < j) (μ x A : ℝ) :
    ∃ g : ℝ → ℝ, AnalyticAt ℝ g 0 ∧ g 0 = coef L 1 j x t ∧
      ∀ᶠ z : ℝ in 𝓝 0, velocity (edge L t) (0,phaseAmp μ x A j z) = z^j * g z := by
  rw [coef_linear]
  apply shifted_factor (f := fun w => velocity (edge L t) (0,w))
    (velocity_analytic (edge_analytic hL x)).curry_right _ μ A hj
  intro m hm y
  change tcoef (fun z => deriv (fun d => L y d z t) 0) m = 0
  rw [← coef_linear]
  exact (ho.linear m hm).self_of_nhds y

theorem kD (hk : 0 < k L t x) (j : ℕ) :
    coef L 1 j x t = k L t x * D L t j x := by
  unfold D
  field_simp

theorem vel_zero (L : Lagrangian) (t x : ℝ) :
    diff (velocity (edge L t)) (0,0,x) = -k L t x := by
  rw [diff_velocity,base_k,neg_neg]
  rfl

theorem quadratic_zero (hL : EdgeData L t) (x : ℝ) :
    diff (diff (edge L t)) (0,0,x) = -k L t x / 2 := by
  rw [diff_twice (edge_analytic hL x),base_k,neg_neg]
  rfl

/-- At the shifted point the diagonal, linear and quadratic terms give U/2. -/
theorem value_factor (hL : EdgeData L t) (ho : Orders L t (2*j) j)
    (hj : 0 < j) (hk : 0 < k L t x) (μ A : ℝ) :
    ∃ g : ℝ → ℝ, AnalyticAt ℝ g 0 ∧ g 0 = U L t j x / 2 ∧
      ∀ᶠ z : ℝ in 𝓝 0, edge L t (curve μ x A (D L t j x) j z) = z^(2*j) * g z := by
  obtain ⟨F,hF,hF0,hF'⟩ := diagonal_factor hL ho hj μ x A
  obtain ⟨G,hG,hG0,hG'⟩ := linear_factor hL ho hj μ x A
  let B := D L t j x
  let r := curve μ x A B j
  let H := diff (diff (edge L t))
  have hH : AnalyticAt ℝ H (0,0,x) := diff_analytic (diff_analytic (edge_analytic hL x))
  have hr := curve_analytic μ x A B j
  have hr0 := curve_zero μ x A B hj
  refine ⟨fun z => F z + B * G z + B^2 * H (r z),
    (hF.add (analyticAt_const.mul hG)).add (analyticAt_const.mul (hH.comp_of_eq hr hr0)),?_,?_⟩
  · dsimp only [r,H]
    rw [hr0,quadratic_zero hL x,hF0,hG0,kD hk]
    unfold U B
    ring
  · filter_upwards [hF',hG'] with z hf hg
    change edge L t (z^j * B, phaseAmp μ x A j z) = _
    rw [split_second (edge L t),hf]
    change deriv (fun u => edge L t (u,phaseAmp μ x A j z)) 0 = _ at hg
    rw [hg,show 2*j = j+j by omega,pow_add]
    dsimp only [H,r,curve]
    ring

/-- In the velocity derivative the two contributions at order j cancel. -/
theorem slope_factor (hL : EdgeData L t) (ho : Orders L t (2*j) j)
    (hj : 0 < j) (hk : 0 < k L t x) (μ A : ℝ) :
    ∃ g : ℝ → ℝ, AnalyticAt ℝ g 0 ∧ g 0 = 0 ∧
      ∀ᶠ z : ℝ in 𝓝 0, velocity (edge L t) (curve μ x A (D L t j x) j z) = z^j * g z := by
  obtain ⟨G,hG,hG0,hG'⟩ := linear_factor hL ho hj μ x A
  let B := D L t j x
  let r := curve μ x A B j
  let J := diff (velocity (edge L t))
  have hJ : AnalyticAt ℝ J (0,0,x) := diff_analytic (velocity_analytic (edge_analytic hL x))
  have hr := curve_analytic μ x A B j
  have hr0 := curve_zero μ x A B hj
  refine ⟨fun z => G z + B * J (r z),
    hG.add (analyticAt_const.mul (hJ.comp_of_eq hr hr0)),?_,?_⟩
  · dsimp only [r,J]
    rw [hr0,vel_zero,hG0,kD hk]
    unfold B
    ring
  · filter_upwards [hG'] with z hg
    change velocity (edge L t) (z^j * B, phaseAmp μ x A j z) = _
    rw [split_first (velocity (edge L t)),hg]
    dsimp only [J,r,curve]
    ring

variable {a : ℝ → ℝ → ℝ}

/-- The new second argument as a function of the old increment. -/
def increment (μ : ℝ) (j : ℕ) (a : ℝ → ℝ → ℝ) (x z t d : ℝ) :=
  d + (amp μ z d)^j * a (x+t+d) t - z^j * a x t

def correction (μ : ℝ) (j : ℕ) (a : ℝ → ℝ → ℝ) (x t : ℝ) :=
  deriv (fun u => a u t) (x+t) + j * μ * a (x+t) t

theorem increment_zero (hD : a (x+t) t - a x t = D L t j x) (μ z : ℝ) :
    increment μ j a x z t 0 = z^j * D L t j x := by
  simp [increment,amp,← hD,mul_sub]

/-- The correction to the derivative of the increment has a factor z^j. -/
theorem increment_deriv (ha : DifferentiableAt ℝ (fun u => a u t) (x+t)) (μ z : ℝ) (j : ℕ) :
    HasDerivAt (increment μ j a x z t) (1 + z^j * correction μ j a x t) 0 := by
  have hi := hasDerivAt_id' (0:ℝ)
  have he : HasDerivAt (fun d : ℝ => Real.exp (μ*d)^j) (j * μ) 0 := by
    have h := (hi.const_mul μ).exp.pow j
    simp at h
    exact h
  have hu : HasDerivAt (fun d => x+t+d) 1 (0:ℝ) := hi.const_add _
  have hf : HasDerivAt (fun d => a (x+t+d) t) (deriv (fun u => a u t) (x+t)) 0 := by
    have hs : HasDerivAt (fun u => a u t) (deriv (fun u => a u t) (x+t)) (x+t+0) := by
      rw [add_zero]
      exact ha.hasDerivAt
    simpa only [Function.comp_def,mul_one] using hs.comp 0 hu
  have hm : HasDerivAt (fun d => Real.exp (μ*d)^j * a (x+t+d) t)
      (correction μ j a x t) 0 := by
    simpa [correction,add_comm] using he.fun_mul hf
  convert (hi.fun_add (hm.const_mul (z^j))).sub_const (z^j * a x t) using 1
  funext d
  simp only [increment,amp,mul_pow,mul_assoc]

theorem transformed_zero (hD : a (x+t) t - a x t = D L t j x) (μ z : ℝ) :
    transformed L (fun y z t => z^j * a y t) μ x 0 z t =
      edge L t (curve μ x (a x t) (D L t j x) j z) := by
  change edge L t (increment μ j a x z t 0, phaseAmp μ x (a x t) j z) = _
  rw [increment_zero hD]
  rfl

/-- Exact chain rule along the changed increment. Both the changed phase
and the changed amplitude are independent of d. -/
theorem transformed_slope (hL : EdgeData L t) (hj : 0 < j)
    (ha : DifferentiableAt ℝ (fun u => a u t) (x+t))
    (hD : a (x+t) t - a x t = D L t j x) (μ : ℝ) :
    ∀ᶠ z : ℝ in 𝓝 0,
      deriv (fun d => transformed L (fun y z t => z^j * a y t) μ x d z t) 0 =
        velocity (edge L t) (curve μ x (a x t) (D L t j x) j z) *
        (1 + z^j * correction μ j a x t) := by
  have ht := (curve_analytic μ x (a x t) (D L t j x) j).continuousAt.tendsto
  rw [curve_zero _ _ _ _ hj] at ht
  filter_upwards [ht.eventually (edge_analytic hL x).eventually_analyticAt] with z hz
  let f := fun r : ℝ => edge L t (r,phaseAmp μ x (a x t) j z)
  have hf : AnalyticAt ℝ f (z^j * D L t j x) := hz.curry_left
  have hf' : HasDerivAt f (deriv f (z^j * D L t j x)) (increment μ j a x z t 0) := by
    rw [increment_zero hD]
    exact hf.differentiableAt.hasDerivAt
  exact (hf'.comp 0 (increment_deriv ha μ z j)).deriv

/-- The actual Taylor coefficients after the vertex change, at a single
phase and step. Only differentiability at the next phase is needed of a. -/
theorem coefficients_at (hL : EdgeData L t) (ho : Orders L t (2*j) j)
    (hj : 0 < j) (hk : 0 < k L t x)
    (ha : DifferentiableAt ℝ (fun u => a u t) (x+t))
    (hD : a (x+t) t - a x t = D L t j x) (μ : ℝ) :
    (∀ m ≤ j, coef (transformed L (fun y z t => z^j * a y t) μ) 1 m x t = 0) ∧
    (∀ m < 2*j, coef (transformed L (fun y z t => z^j * a y t) μ) 0 m x t = 0) ∧
    coef (transformed L (fun y z t => z^j * a y t) μ) 0 (2*j) x t = U L t j x / 2 := by
  let L' := transformed L (fun y z t => z^j * a y t) μ
  obtain ⟨F,hF,hF0,hF'⟩ := value_factor hL ho hj hk μ (a x t)
  obtain ⟨G,hG,hG0,hG'⟩ := slope_factor hL ho hj hk μ (a x t)
  have heF : ∀ᶠ z : ℝ in 𝓝 0, L' x 0 z t = z^(2*j) * F z := by
    filter_upwards [hF'] with z hz
    exact (transformed_zero hD μ z).trans hz
  let J := fun z : ℝ => G z * (1 + z^j * correction μ j a x t)
  have hJ : AnalyticAt ℝ J 0 := by
    unfold J
    exact hG.mul (by fun_prop)
  have heJ : ∀ᶠ z : ℝ in 𝓝 0, deriv (fun d => L' x d z t) 0 = z^j * J z := by
    filter_upwards [hG',transformed_slope hL hj ha hD μ] with z hg hs
    unfold L' J
    rw [hs,hg,mul_assoc]
  have hval := leading_order hF heF
  have hlin := leading_order hJ heJ
  refine ⟨?_,?_,?_⟩
  · intro m hm
    rw [coef_linear]
    rcases hm.eq_or_lt with h | h
    · subst m
      exact hlin.2.trans (by simp only [J,hG0,zero_mul])
    · exact hlin.1 m h
  · intro m hm
    rw [coef_diagonal]
    exact hval.1 m hm
  · rw [coef_diagonal]
    exact hval.2.trans hF0

variable {I : Set ℝ}

/-- Even-order vertex change at every phase and step in I, before the
endpoint potential of degree 2*j is subtracted. -/
theorem coefficients (hL : ∀ t ∈ I, EdgeData L t)
    (ho : ∀ t ∈ I, Orders L t (2*j) j) (hj : 0 < j)
    (hk : ∀ t ∈ I, ∀ x, 0 < k L t x)
    (ha : ∀ t ∈ I, ∀ x, AnalyticAt ℝ (Function.uncurry a) (x,t))
    (hD : ∀ t ∈ I, ∀ x, a (x+t) t - a x t = D L t j x) (μ : ℝ) :
    ∀ t ∈ I, ∀ x,
      (∀ m ≤ j, coef (transformed L (fun y z t => z^j * a y t) μ) 1 m x t = 0) ∧
      (∀ m < 2*j, coef (transformed L (fun y z t => z^j * a y t) μ) 0 m x t = 0) ∧
      coef (transformed L (fun y z t => z^j * a y t) μ) 0 (2*j) x t = U L t j x / 2 := by
  intro t ht x
  exact coefficients_at (hL t ht) (ho t ht) hj (hk t ht x)
    (ha t ht (x+t)).curry_left.differentiableAt (hD t ht x) μ

/-- Neighborhood form for continuing the induction on an open set of steps. -/
theorem orders (hI : IsOpen I) (hL : ∀ t ∈ I, EdgeData L t)
    (ho : ∀ t ∈ I, Orders L t (2*j) j) (hj : 0 < j)
    (hk : ∀ t ∈ I, ∀ x, 0 < k L t x)
    (ha : ∀ t ∈ I, ∀ x, AnalyticAt ℝ (Function.uncurry a) (x,t))
    (hD : ∀ t ∈ I, ∀ x, a (x+t) t - a x t = D L t j x) (μ : ℝ) :
    ∀ t ∈ I,
      Orders (transformed L (fun y z t => z^j * a y t) μ) t (2*j) (j+1) ∧
      ∀ x, coef (transformed L (fun y z t => z^j * a y t) μ) 0 (2*j) x t = U L t j x / 2 := by
  have h := coefficients hL ho hj hk ha hD μ
  intro t ht
  refine ⟨⟨?_,?_⟩,fun x => (h t ht x).2.2⟩
  · intro m hm
    filter_upwards [hI.mem_nhds ht] with u hu x
    exact (h u hu x).2.1 m hm
  · intro m hm
    filter_upwards [hI.mem_nhds ht] with u hu x
    exact (h u hu x).1 m (Nat.le_of_lt_succ hm)

end StageChange
end PrimePeriod
end
