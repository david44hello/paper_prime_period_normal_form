-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Mathlib
public import PrimePeriod.RigidityHeight

@[expose] public section
noncomputable section
namespace PrimePeriod.Rigidity

open Filter Set Real PrimePeriod.Crossing intervalIntegral
open scoped Topology

variable {μ T c : ℝ} {V H W v J : ℝ → ℝ}

/-- Mechanical energy. -/
def energy (μ : ℝ) (V H W v : ℝ → ℝ) (x : ℝ) :=
  deriv (Y v) x ^ 2 / 2 - U μ V H W x (Y v x)

theorem U_apply (μ : ℝ) (V H W v : ℝ → ℝ) (x : ℝ) :
    U μ V H W x (Y v x) = V (Y v x) + M μ v x * W (Y v x) +
      M μ v x ^ 2 * H (Y v x) / 2 := by simp [U, M, Y]

theorem Extremal.yd (h : Extremal μ T c V H W v) (x : ℝ) :
    HasDerivAt (Y v) (deriv (Y v) x) x :=
  ((hasDerivAt_id' x).fun_add (h.smooth.differentiable (by norm_num) x).hasDerivAt).differentiableAt.hasDerivAt

theorem Extremal.m_deriv (h : Extremal μ T c V H W v) (x : ℝ) :
    HasDerivAt (M μ v) (M μ v x * (μ * (deriv (Y v) x - 1))) x := by
  have hd := (h.smooth.differentiable (by norm_num) x).hasDerivAt
  have hy : deriv (Y v) x = 1 + deriv v x := ((hasDerivAt_id' x).fun_add hd).deriv
  rw [hy, add_sub_cancel_left]
  exact (hd.const_mul μ).exp

theorem Extremal.energy_period (h : Extremal μ T c V H W v) (hr : Regular μ T V H W) :
    Function.Periodic (energy μ V H W v) T := by
  intro x
  have hy (t : ℝ) : Y v (t+T) = Y v t + T := by rw [Y,Y,h.loop.1 t]; ring
  have hs := (h.yd (x+T)).comp x ((hasDerivAt_id' x).add_const T)
  simp only [Function.comp_def,hy,mul_one] at hs
  have he := hs.unique ((h.yd x).add_const T)
  simp only [energy,U_apply]
  simp only [he,hy,hr.pV _,hr.pW _,hr.pH _,M,h.loop.1 x]

theorem Extremal.energy_deriv (h : Extremal μ T c V H W v) (hr : Regular μ T V H W) (x : ℝ) :
    HasDerivAt (energy μ V H W v)
      (μ*(M μ v x * W (Y v x) + M μ v x ^ 2 * H (Y v x))) x := by
  have dv := (hr.hV (Y v x)).differentiableAt.hasDerivAt
  have dw := (hr.hW (Y v x)).differentiableAt.hasDerivAt
  have dh := (hr.hH (Y v x)).differentiableAt.hasDerivAt
  have de := (((hasDerivAt_id' (Y v x)).sub_const x).const_mul μ).exp
  have dy := ((dv.fun_add (de.fun_mul dw)).fun_add (((de.pow 2).fun_mul dh).div_const 2)).deriv
  change deriv (U μ V H W x) (Y v x) = _ at dy
  have hm : exp (μ*(Y v x-x)) = M μ v x := by simp [Y,M]
  simp only [hm, Pi.pow_apply] at dy
  have ep := h.equation x
  rw [dy] at ep
  have dm := h.m_deriv x
  have dt := ((dv.comp x (h.yd x)).fun_add
    (dm.fun_mul (dw.comp x (h.yd x)))).fun_add
    (((dm.pow 2).fun_mul (dh.comp x (h.yd x))).div_const 2)
  have dd := ((ep.pow 2).div_const 2).fun_sub dt
  unfold energy
  simp only [U_apply]
  convert dd using 1
  · rfl
  · simp only [Function.comp_apply, Pi.pow_apply]
    ring

/-- Integrating factor comparison for periodic functions. Every point controls
every other one with a loss of at most exp(-kT). -/
theorem damped {k : ℝ} {f g : ℝ → ℝ} (hT : 0 < T) (hk : 0 < k)
    (hp : Function.Periodic f T) (hd : ∀ x, HasDerivAt f (g x) x)
    (hn : ∀ x, 0 ≤ g x + k*f x) :
    (∀ x, 0 ≤ f x) ∧ (∀ x y, exp (-(k*T))*f x ≤ f y) := by
  have hh (x : ℝ) := (((hasDerivAt_id' x).const_mul k).exp.fun_mul (hd x))
  have hm : Monotone (fun x => exp (k*x) * f x) := by
    apply monotone_of_hasDerivAt_nonneg hh
    intro x
    dsimp
    linarith [mul_nonneg (exp_pos (k*x)).le (hn x)]
  have hpos (x : ℝ) : 0 ≤ f x := by
    have he := hm (le_add_of_nonneg_right hT.le : x ≤ x+T)
    simp only [hp x] at he
    exact nonneg_of_mul_nonneg_right (show 0 ≤ (exp (k*(x+T)) - exp (k*x))*f x by
      rw [sub_mul]; exact sub_nonneg.mpr he)
      (sub_pos.mpr (exp_lt_exp.mpr (mul_lt_mul_of_pos_left (lt_add_of_pos_right _ hT) hk)))
  refine ⟨hpos,fun x y => ?_⟩
  obtain ⟨n,hn',_⟩ := existsUnique_add_zsmul_mem_Ico hT y x
  have he := hm hn'.1
  simp only [hp.zsmul n y] at he
  apply le_of_mul_le_mul_left _ (exp_pos (k*(x+T)))
  rw [← mul_assoc, ← exp_add, show k*(x+T) + -(k*T) = k*x by ring]
  exact he.trans (mul_le_mul_of_nonneg_right
    (exp_le_exp.mpr (mul_le_mul_of_nonneg_left hn'.2.le hk.le)) (hpos y))

/-- A common positive bound for the lower order terms. -/
theorem Regular.bound (hr : Regular μ T V H W) :
    ∃ K : ℝ, 0 < K ∧ (∀ x, |V x| ≤ K) ∧ (∀ x, |W x| ≤ K) := by
  obtain ⟨a,ha⟩ := periodic_max hr.period (f := fun t => |V t|)
    (fun t => by simp only [hr.pV t])
    (continuous_iff_continuousAt.mpr (fun t => (hr.hV t).continuousAt.abs))
  obtain ⟨b,hb⟩ := periodic_max hr.period (f := fun t => |W t|)
    (fun t => by simp only [hr.pW t])
    (continuous_iff_continuousAt.mpr (fun t => (hr.hW t).continuousAt.abs))
  exact ⟨|V a|+|W b|+1,by positivity, fun t => by linarith [ha t, abs_nonneg (W b)],
    fun t => by linarith [hb t, abs_nonneg (V a)]⟩

/-- Mean energy from E' + μE = μ(L - 2V - MW). -/
theorem Extremal.mean_energy (h : Extremal μ T c V H W v) (hr : Regular μ T V H W) :
    (∫ x in (0:ℝ)..T, energy μ V H W v x) =
      c - ∫ x in (0:ℝ)..T, 2 * V (Y v x) + M μ v x * W (Y v x) := by
  have hy : Continuous (Y v) := continuous_iff_continuousAt.mpr fun x => (h.yd x).continuousAt
  have hp : Continuous (deriv (Y v)) :=
    continuous_iff_continuousAt.mpr fun x => (h.equation x).continuousAt
  have hm : Continuous (M μ v) :=
    continuous_iff_continuousAt.mpr fun x => (h.m_deriv x).continuousAt
  have hv : Continuous (V ∘ Y v) :=
    (continuous_iff_continuousAt.mpr fun x => (hr.hV x).continuousAt).comp hy
  have hw : Continuous (W ∘ Y v) :=
    (continuous_iff_continuousAt.mpr fun x => (hr.hW x).continuousAt).comp hy
  have hh : Continuous (H ∘ Y v) :=
    (continuous_iff_continuousAt.mpr fun x => (hr.hH x).continuousAt).comp hy
  let d := fun x => 2 * V (Y v x) + M μ v x * W (Y v x)
  let l := fun x => straight μ V H W x (Y v x) (deriv (Y v) x)
  let e := energy μ V H W v
  have hc : Continuous e := continuous_iff_continuousAt.mpr fun x => (h.energy_deriv hr x).continuousAt
  have hd : Continuous d := (continuous_const.mul hv).add (hm.mul hw)
  have hl : Continuous l := by
    unfold l straight
    simp only [U_apply]
    exact ((hp.pow 2).div_const _).add ((hv.add (hm.mul hw)).add
      (((hm.pow 2).mul hh).div_const _))
  have he (x : ℝ) : HasDerivAt e (μ * (l x - d x - e x)) x := by
    convert h.energy_deriv hr x using 1
    simp only [l,d,e,energy,straight,U_apply]
    ring
  have hi := integral_eq_sub_of_hasDerivAt (a := (0:ℝ)) (b := T) (fun x _ => he x)
    ((continuous_const.mul ((hl.sub hd).sub hc)).intervalIntegrable _ _)
  have hper : e T = e 0 := by simpa [e] using h.energy_period hr 0
  rw [hper, sub_self, integral_const_mul, integral_sub
    (f := fun x => l x - d x) ((hl.sub hd).intervalIntegrable _ _) (hc.intervalIntegrable _ _),
    integral_sub (hl.intervalIntegrable _ _) (hd.intervalIntegrable _ _)] at hi
  have hf := (mul_eq_zero.mp hi).resolve_left hr.pos.ne'
  exact (sub_eq_zero.mp hf).symm.trans (by rw [show (∫ x in (0:ℝ)..T, l x) = c from h.value])


/-- E' + 2μE controls E from above after integrating over a forward period.
The mean formula avoids a separate kinetic-energy estimate. -/
theorem upper_energy : UpperGap := by
  intro μ T c V H W hr
  obtain ⟨K,hK,hV,hW⟩ := hr.bound
  let e := exp (-(2*μ*T))
  let A := (|c| + 5*K*T)/(T*e)
  have he : 0 < e := exp_pos _
  have hT := hr.period
  have hμ := hr.pos
  have hA : 0 < A := by unfold A; positivity
  refine ⟨2*A+8*K,by positivity,?_⟩
  intro v h R h1 hR x
  let E := energy μ V H W v
  let d := fun t => 2 * V (Y v t) + M μ v t * W (Y v t)
  have hc : Continuous E := continuous_iff_continuousAt.mpr fun t => (h.energy_deriv hr t).continuousAt
  have hy : Continuous (Y v) := continuous_iff_continuousAt.mpr fun t => (h.yd t).continuousAt
  have hm : Continuous (M μ v) := continuous_iff_continuousAt.mpr fun t => (h.m_deriv t).continuousAt
  have hd : Continuous d :=
    (continuous_const.mul ((continuous_iff_continuousAt.mpr
      (fun x => (hr.hV x).continuousAt)).comp hy)).add (hm.mul
      ((continuous_iff_continuousAt.mpr (fun x => (hr.hW x).continuousAt)).comp hy))
  have hv (t : ℝ) : - (K*R) ≤ V (Y v t) ∧ V (Y v t) ≤ K*R :=
    abs_le.mp ((hV _).trans (le_mul_of_one_le_right hK.le h1))
  have hw (t : ℝ) : -(K*R) ≤ M μ v t * W (Y v t) ∧ M μ v t * W (Y v t) ≤ K*R := by
    apply abs_le.mp
    rw [abs_mul, abs_of_pos (show 0 < M μ v t from exp_pos _), mul_comm K]
    exact mul_le_mul (hR t) (hW _) (abs_nonneg _) (by linarith)
  have hp : Function.Periodic (fun t => E t + 2*K*R) T :=
    fun t => by simp only [E,h.energy_period hr t]
  have hk (t : ℝ) : 0 ≤ μ*(M μ v t * W (Y v t) + M μ v t ^ 2 * H (Y v t)) +
      2*μ*(E t + 2*K*R) := by
    have hn : 0 ≤ deriv (Y v) t ^ 2 - 2*V (Y v t) - M μ v t * W (Y v t) + 4*K*R := by
      linarith [(hv t).2,(hw t).2,sq_nonneg (deriv (Y v) t),mul_pos hK (show 0 < R by linarith)]
    simp only [E,energy,U_apply]
    linarith [mul_nonneg hμ.le hn]
  obtain ⟨hlow,hprop⟩ := damped hT (mul_pos (by norm_num) hμ : 0 < 2*μ) hp
    (fun t => (h.energy_deriv hr t).add_const _) hk
  have hpt (t : ℝ) : e*(E x+2*K*R) - 5*K*R ≤ E t + d t := by
    unfold d
    have hle : e*(E x+2*K*R) ≤ E t + 2*K*R := hprop x t
    linarith [(hv t).1,(hw t).1]
  have hi := integral_mono hT.le intervalIntegrable_const
    ((hc.intervalIntegrable 0 T (μ := MeasureTheory.volume)).add (hd.intervalIntegrable 0 T))
    hpt
  rw [integral_const, sub_zero, smul_eq_mul, integral_add (hc.intervalIntegrable _ _)
    (hd.intervalIntegrable _ _)] at hi
  have hmean : (∫ t in (0:ℝ)..T, E t) = c - ∫ t in (0:ℝ)..T, d t := h.mean_energy hr
  rw [hmean] at hi
  have hupper : E x ≤ A * R := by
    unfold A
    rw [div_mul_eq_mul_div,le_div_iff₀ (by positivity)]
    have hKR : 0 ≤ T*e*K*R := mul_nonneg (by positivity) (by linarith)
    linarith [le_abs_self c,le_mul_of_one_le_right (abs_nonneg c) h1]
  have hbot : 0 ≤ E x + 2*K*R := hlow x
  simp only [E,energy,U_apply] at hupper hbot
  have hx : 0 ≤ A*R := mul_nonneg hA.le (by linarith)
  rw [abs_le]
  constructor <;> linarith [(hv x).1,(hv x).2,(hw x).1,(hw x).2,
    mul_pos hK (show 0 < R by linarith)]


theorem Extremal.slope_at_min (h : Extremal μ T c V H W v) {x : ℝ}
    (hx : ∀ y, v x ≤ v y) : deriv (Y v) x = 1 := by
  have he : IsLocalMin v x := Filter.Eventually.of_forall hx
  have hd := (h.smooth.differentiable (by norm_num) x).hasDerivAt
  unfold Y
  simpa only [he.deriv_eq_zero, add_zero] using ((hasDerivAt_id' x).fun_add hd).deriv

/-- Lower bound by a periodic subsolution. The forcing of E + K - μMJ
under ∂ + μ equals μ times the completed square plus μ(K - V).
A second application of the periodic comparison transports the estimate
from an arbitrary x to every point y. -/
theorem lower_energy (h : Extremal μ T c V H W v) (hr : Regular μ T V H W)
    (hs : Shape μ T H) (hj : Smoothing μ T H J) {K : ℝ} (hV : ∀ t, |V t| ≤ K)
    (x y : ℝ) :
    exp (-(μ*T)) * (μ * (M μ v x * J (Y v x))) ≤ energy μ V H W v y + K := by
  let E := energy μ V H W v
  let F := fun t => M μ v t * J (Y v t)
  have hp : Function.Periodic (fun t => E t + K) T :=
    fun t => by simp only [E,h.energy_period hr t]
  have hq : Function.Periodic (fun t => E t + K - μ * F t) T := by
    intro t
    have hy : Y v (t+T) = Y v t + T := by rw [Y,Y,h.loop.1 t]; ring
    simp only [E,F,h.energy_period hr t,hy,hj.per _,M,h.loop.1 t]
  have hd (t : ℝ) : HasDerivAt F
      (M μ v t * Real.sqrt (H (Y v t)) * deriv (Y v) t - μ*F t) t := by
    have hf := (h.m_deriv t).fun_mul ((hj.ode (Y v t)).comp t (h.yd t))
    convert hf using 1
    · rfl
    · simp only [F,Function.comp_apply]
      ring
  have hde (t : ℝ) := (h.energy_deriv hr t).add_const K
  have hdf (t : ℝ) := (hde t).fun_sub ((hd t).const_mul μ)
  have hm := hr.pos
  have hfirst : 0 ≤ E x + K - μ * F x := by
    refine (damped hr.period hm hq hdf ?_).1 x
    intro t
    simp only [E, energy, U_apply]
    have hsq := mul_nonneg hm.le (sq_nonneg
      (deriv (Y v) t - M μ v t * Real.sqrt (H (Y v t))))
    have hroot := Real.sq_sqrt (hs.nonneg (Y v t))
    have hv := mul_nonneg hm.le (sub_nonneg.mpr (abs_le.mp (hV (Y v t))).2)
    linear_combination hsq / 2 + hv + μ * M μ v t ^ 2 / 2 * hroot
  refine (mul_le_mul_of_nonneg_left (sub_nonneg.mp hfirst) (exp_pos _).le).trans ?_
  refine (damped hr.period hm hp hde ?_).2 x y
  intro t
  simp only [E, energy, U_apply]
  have hs' := mul_nonneg (sq_nonneg (M μ v t)) (hs.nonneg (Y v t))
  have hnon : 0 ≤ deriv (Y v) t ^ 2 / 2 + M μ v t ^ 2 * H (Y v t) / 2 +
      (K - V (Y v t)) := by linarith [sq_nonneg (deriv (Y v) t), (abs_le.mp (hV (Y v t))).2]
  linarith [mul_nonneg hm.le hnon]

/-- Large extrema have comparable amplitudes, uniformly over all extremals. -/
theorem minimum_energy : MinimumGap := by
  intro μ T c V H W hr hs
  obtain ⟨K,hK,hV,hW⟩ := hr.bound
  obtain ⟨J,hj⟩ := smoothing_exists hr.period hr.pos hs.cont hr.pH
  obtain ⟨z,hz⟩ := periodic_max hr.period (f := fun t => -J t)
    (fun t => by simp only [hj.per t]) hj.smooth.continuous.neg
  have hjz := hj.positive hr.period hr.pos hs.cont hr.pH hs.nonneg hs.nonzero z
  let a := exp (-(μ*T)) * μ * J z
  have hm := hr.pos
  have ha : 0 < a := by unfold a; positivity
  refine ⟨a/(2*K), (1+4*K)/a, by positivity, ?_⟩
  intro v h x hx y
  obtain ⟨m,hmin⟩ := periodic_max hr.period (f := fun t => -v t)
    (fun t => by simp only [h.loop.1 t]) h.smooth.continuous.neg
  have hmv (t : ℝ) : v m ≤ v t := neg_le_neg_iff.mp (hmin t)
  have hlo := lower_energy h hr hs hj hV x m
  have hj' : J z ≤ J (Y v x) := neg_le_neg_iff.mp (hz _)
  have hp : 0 < M μ v x := exp_pos _
  have hle : a * M μ v x ≤ energy μ V H W v m + K := by
    unfold a
    refine le_trans ?_ hlo
    linarith [mul_le_mul_of_nonneg_left hj' (mul_pos (mul_pos (exp_pos (-(μ*T))) hm) hp).le]
  rw [energy, h.slope_at_min hmv, U_apply] at hle
  have hneg := mul_nonneg (sq_nonneg (M μ v m)) (hs.nonneg (Y v m))
  have hw := mul_le_mul_of_nonneg_left (abs_le.mp (hW (Y v m))).1
    (show 0 ≤ M μ v m from (exp_pos _).le)
  have hmy : M μ v m ≤ M μ v y :=
    exp_le_exp.mpr (mul_le_mul_of_nonneg_left (hmv y) hm.le)
  rw [div_mul_eq_mul_div,div_le_iff₀ (by positivity)]
  linarith [(div_le_iff₀ ha).mp hx, (abs_le.mp (hV (Y v m))).1,
    mul_le_mul_of_nonneg_right hmy hK.le]

end PrimePeriod.Rigidity
