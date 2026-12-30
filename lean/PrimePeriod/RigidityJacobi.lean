-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Mathlib
public import PrimePeriod.RigidityEnergy

@[expose] public section
noncomputable section
namespace PrimePeriod.Rigidity

open Filter Set Real intervalIntegral
open scoped Topology

/-- Scalar linearized equation along a trajectory. -/
structure Jacobi (q j : ℝ → ℝ) : Prop where
  diff : Differentiable ℝ j
  ode : ∀ x, HasDerivAt (deriv j) (q x * j x) x

variable {q j k : ℝ → ℝ} {T : ℝ}

theorem Jacobi.deriv_cont (hj : Jacobi q j) : Continuous (deriv j) :=
  continuous_iff_continuousAt.mpr fun x => (hj.ode x).continuousAt

theorem Jacobi.deriv_periodic (hj : Jacobi q j) (hp : Function.Periodic j T) :
    Function.Periodic (deriv j) T := by
  intro x
  have hd := (hj.diff (x+T)).hasDerivAt.comp x ((hasDerivAt_id' x).add_const T)
  simp only [Function.comp_def, hp _, mul_one] at hd
  exact hd.unique (hj.diff x).hasDerivAt

/-- Quantitative comparison of Cauchy data by a scalar integrating factor. -/
theorem Jacobi.data_bound (hj : Jacobi q j) (hT : 0 < T) (hp : Function.Periodic j T)
    {K : ℝ} (hK : 0 < K) (hq : ∀ x, |1+q x| ≤ K) (x y : ℝ) :
    exp (-(K*T)) * (j x ^ 2 + deriv j x ^ 2) ≤ j y ^ 2 + deriv j y ^ 2 := by
  let S := fun t => j t ^ 2 + deriv j t ^ 2
  have hs : Function.Periodic S T :=
    fun t => by simp only [S,hp t,hj.deriv_periodic hp t]
  have hd (t : ℝ) : HasDerivAt S (2 * (1+q t) * j t * deriv j t) t := by
    have ht := (((hj.diff t).hasDerivAt).pow 2).fun_add ((hj.ode t).pow 2)
    convert ht using 1
    ring
  refine (damped hT hK hs hd ?_).2 x y
  intro t
  change 0 ≤ 2 * (1+q t) * j t * deriv j t + K * (j t ^ 2 + deriv j t ^ 2)
  obtain ⟨hl,hu⟩ := abs_le.mp (hq t)
  linarith [mul_nonneg (sub_nonneg.mpr hu) (sq_nonneg (j t - deriv j t)),
    mul_nonneg (show 0 ≤ K+(1+q t) by linarith) (sq_nonneg (j t + deriv j t))]

/-- A normalized nonnegative periodic Jacobi field cannot vanish. -/
theorem Jacobi.positive (hj : Jacobi q j) (hT : 0 < T) (hp : Function.Periodic j T)
    (hc : Continuous q) (hqp : Function.Periodic q T) (hn : ∀ x, 0 ≤ j x)
    (hne : ∃ x, j x = 1) (x : ℝ) : 0 < j x := by
  obtain ⟨m,hm⟩ := periodic_max hT (f := fun t => |1+q t|)
    (fun t => by simp only [hqp t]) (continuous_const.add hc).abs
  have hk (t : ℝ) : |1+q t| ≤ |1+q m|+1 := by linarith [hm t]
  obtain ⟨a,ha⟩ := hne
  by_contra! hx
  have hz := le_antisymm hx (hn x)
  have hmin : IsLocalMin j x := Eventually.of_forall fun t => hz.trans_le (hn t)
  have he := hj.data_bound hT hp (by positivity) hk a x
  rw [hz,hmin.deriv_eq_zero,ha] at he
  have hpos : 0 < exp (-((|1+q m|+1)*T)) * ((1:ℝ)^2 + deriv j a ^ 2) := by positivity
  linarith

theorem Jacobi.wronskian (hj : Jacobi q j) (hk : Jacobi q k) (x : ℝ) :
    j x * deriv k x - deriv j x * k x = j 0 * deriv k 0 - deriv j 0 * k 0 := by
  let w := fun t => j t * deriv k t - deriv j t * k t
  have hd (t : ℝ) : HasDerivAt w 0 t := by
    convert (((hj.diff t).hasDerivAt.fun_mul (hk.ode t)).fun_sub
      ((hj.ode t).fun_mul (hk.diff t).hasDerivAt)) using 1
    ring
  exact is_const_of_deriv_eq_zero (fun t => (hd t).differentiableAt)
    (fun t => (hd t).deriv) x 0

theorem Jacobi.ratio (hj : Jacobi q j) (hk : Jacobi q k) (hp : ∀ t, 0 < j t) (x : ℝ) :
    k x / j x - k 0 / j 0 = (j 0 * deriv k 0 - deriv j 0 * k 0) *
      ∫ t in (0:ℝ)..x, (j t ^ 2)⁻¹ := by
  let w := j 0 * deriv k 0 - deriv j 0 * k 0
  have hd (t : ℝ) : HasDerivAt (fun z => k z / j z) (w * (j t ^ 2)⁻¹) t := by
    have ht := (hk.diff t).hasDerivAt.div (hj.diff t).hasDerivAt (hp t).ne'
    rw [mul_comm (deriv k t), mul_comm (k t), hj.wronskian hk, div_eq_mul_inv] at ht
    exact ht
  have hi : Continuous (fun t => (j t ^ 2)⁻¹) :=
    (hj.diff.continuous.pow 2).inv₀ (fun t => pow_ne_zero _ (hp t).ne')
  have he := integral_eq_sub_of_hasDerivAt (a := (0:ℝ)) (b := x) (fun t _ => hd t)
    ((continuous_const.mul hi).intervalIntegrable _ _)
  rw [integral_const_mul] at he
  exact he.symm

theorem Jacobi.shooting_value (hj : Jacobi q j) (hk : Jacobi q k) (hp : ∀ t, 0 < j t)
    (hk0 : k 0 = 0) (hk1 : deriv k 0 = 1) (x : ℝ) :
    k x = j 0 * j x * ∫ t in (0:ℝ)..x, (j t ^ 2)⁻¹ := by
  have he := hj.ratio hk hp x
  rw [hk0,hk1,zero_div,sub_zero,mul_zero,sub_zero,mul_one,div_eq_iff (hp x).ne'] at he
  rw [he]
  ring

theorem Jacobi.shooting_pos (hj : Jacobi q j) (hk : Jacobi q k) (hp : ∀ t, 0 < j t)
    (hk0 : k 0 = 0) (hk1 : deriv k 0 = 1) (hT : 0 < T) : 0 < k T := by
  rw [hj.shooting_value hk hp hk0 hk1]
  have hi : Continuous (fun t => (j t ^ 2)⁻¹) :=
    (hj.diff.continuous.pow 2).inv₀ (fun t => pow_ne_zero _ (hp t).ne')
  exact mul_pos (mul_pos (hp 0) (hp T)) (intervalIntegral_pos_of_pos (hi.intervalIntegrable _ _)
    (fun t => inv_pos.mpr (pow_pos (hp t) _)) hT)

/-- The continued initial-value derivative is forced to equal j / j(0). -/
theorem Jacobi.dirichlet (hj : Jacobi q j) (hk : Jacobi q k) (hp : ∀ t, 0 < j t)
    (hpj : Function.Periodic j T) (hk0 : k 0 = 1) (hkT : k T = 1) (hT : 0 < T)
    (x : ℝ) : k x = j x / j 0 := by
  have hi : Continuous (fun t => (j t ^ 2)⁻¹) :=
    (hj.diff.continuous.pow 2).inv₀ (fun t => pow_ne_zero _ (hp t).ne')
  have hpos := intervalIntegral_pos_of_pos (hi.intervalIntegrable 0 T)
    (fun t => inv_pos.mpr (pow_pos (hp t) _)) hT
  have h := hj.ratio hk hp T
  rw [hkT,show j T = j 0 by simpa using hpj 0,sub_eq_zero.mpr (by rw [hk0])] at h
  have hw := (mul_eq_zero.mp h.symm).resolve_right hpos.ne'
  have he := hj.ratio hk hp x
  rw [hw,zero_mul,sub_eq_zero,hk0,div_eq_iff (hp x).ne'] at he
  rw [he]
  ring

end PrimePeriod.Rigidity
