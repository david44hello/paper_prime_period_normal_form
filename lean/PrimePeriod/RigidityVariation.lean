-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Mathlib
public import PrimePeriod.CrossingBase

@[expose] public section

noncomputable section
namespace PrimePeriod.Rigidity

open Filter Set MeasureTheory intervalIntegral
open scoped Topology NNReal Interval

open PrimePeriod.Crossing Real

variable {μ T : ℝ} {V H W J v : ℝ → ℝ} {P : ℝ → ℝ → ℝ} {G : ℝ × ℝ → ℝ}

/-- W is the signed J₀. -/
def U (μ : ℝ) (V H W : ℝ → ℝ) (x y : ℝ) :=
  V y + Real.exp (μ*(y-x)) * W y + Real.exp (μ*(y-x))^2 * H y / 2

/-- A primitive on the covering plane of the closed one-form of the foliation. -/
structure Calibration (μ T : ℝ) (V H W : ℝ → ℝ) (P : ℝ → ℝ → ℝ)
    (G : ℝ × ℝ → ℝ) : Prop where
  smooth : ContDiff ℝ 1 G
  slope : ∀ x y, P (x+T) (y+T) = P x y
  gradient : ∀ x y t p, fderiv ℝ G (x,y) (t,p) =
    (U μ V H W x y - P x y ^ 2 / 2) * t + P x y * p

def periodValue (T : ℝ) (G : ℝ × ℝ → ℝ) := G (T,T) - G (0,0)

theorem Calibration.period (h : Calibration μ T V H W P G) (a : ℝ) :
    G (T,a+T) - G (0,a) = periodValue T G := by
  have hd (x : ℝ) : HasDerivAt (fun t => G (T,t+T) - G (0,t)) 0 x := by
    have h₁ := (h.smooth.differentiable one_ne_zero (T,x+T)).hasFDerivAt.comp_hasDerivAt x
      ((hasDerivAt_const x T).prodMk ((hasDerivAt_id' x).add_const T))
    have h₂ := (h.smooth.differentiable one_ne_zero (0,x)).hasFDerivAt.comp_hasDerivAt x
      ((hasDerivAt_const x (0:ℝ)).prodMk (hasDerivAt_id' x))
    have hp : P T (x+T) = P 0 x := by simpa using h.slope 0 x
    simpa [Function.comp_def, h.gradient, hp] using h₁.fun_sub h₂
  have he := is_const_of_deriv_eq_zero (fun x => (hd x).differentiableAt)
    (fun x => (hd x).deriv) a 0
  simpa [periodValue] using he

theorem lipY (hv : Loop T v) : ∃ K : ℝ≥0, LipschitzWith K (Y v) := by
  obtain ⟨k,hk⟩ := hv.2
  exact ⟨_, LipschitzWith.id.add hk⟩

theorem action_integrable (hv : Loop T v) (hH : Continuous H) (hD : Continuous W) :
    IntervalIntegrable (density μ H W v) volume 0 T := by
  obtain ⟨k,hk⟩ := lipY hv
  obtain ⟨_,hl⟩ := hv.2
  have hm : Continuous (M μ v) := (continuous_const.mul hl.continuous).rexp
  have hh := hm.mul (hH.comp hk.continuous).sqrt
  have hb : Continuous (fun x => ((k:ℝ) + |M μ v x * Real.sqrt (H (Y v x))|)^2 / 2) :=
    ((continuous_const.add hh.abs).pow 2).div_const _
  refine IntervalIntegrable.add ?_ ((hm.mul (hD.comp hk.continuous)).intervalIntegrable _ _)
  apply (hb.intervalIntegrable (0:ℝ) T).mono_fun'
  · exact ((((measurable_deriv _).sub hh.measurable).pow_const 2).div_const _).aestronglyMeasurable
  · apply Filter.Eventually.of_forall
    intro x
    dsimp
    rw [abs_of_nonneg (by positivity)]
    apply div_le_div_of_nonneg_right _ (by norm_num)
    rw [← sq_abs]
    have hn := norm_deriv_le_of_lipschitz (x₀ := x) hk
    rw [Real.norm_eq_abs] at hn
    exact pow_le_pow_left₀ (abs_nonneg _) ((abs_sub _ _).trans (add_le_add_left hn _)) _

/-- Solve J' + μJ = √H with periodic boundary condition. -/
structure Smoothing (μ T : ℝ) (H J : ℝ → ℝ) : Prop where
  smooth : ContDiff ℝ 1 J
  per : Function.Periodic J T
  ode : ∀ x, HasDerivAt J (Real.sqrt (H x) - μ * J x) x

def offset (μ : ℝ) (W J : ℝ → ℝ) := fun y => W y + μ * J y

def adjusted (μ : ℝ) (J : ℝ → ℝ) (G : ℝ × ℝ → ℝ) (v : ℝ → ℝ) :=
  fun x => G (x, Y v x) - M μ v x * J (Y v x)

theorem adjusted_ac (h : Calibration μ T V H W P G) (hj : Smoothing μ T H J)
    (hv : Loop T v) : AbsolutelyContinuousOnInterval (adjusted μ J G v) 0 T := by
  have hc : ContDiff ℝ 1 (fun z : ℝ × ℝ => G (z.1,z.1 + z.2) -
      Real.exp (μ * z.2) * J (z.1 + z.2)) :=
    (h.smooth.comp (contDiff_fst.prodMk (contDiff_fst.add contDiff_snd))).sub
      ((contDiff_const.mul contDiff_snd).exp.mul (hj.smooth.comp (contDiff_fst.add contDiff_snd)))
  obtain ⟨k,hk⟩ := hv.2
  have hg := LipschitzWith.id.prodMk hk
  obtain ⟨_,hl⟩ := LocallyLipschitzOn.exists_lipschitzOnWith_of_compact
    (isCompact_uIcc.image hg.continuous) hc.locallyLipschitz.locallyLipschitzOn
  exact (hl.comp hg.lipschitzOnWith (mapsTo_image _ _)).absolutelyContinuousOnInterval

theorem adjusted_period (h : Calibration μ T V H W P G) (hj : Smoothing μ T H J)
    (hv : Loop T v) :
    (∫ x in (0:ℝ)..T, deriv (adjusted μ J G v) x) = periodValue T G := by
  rw [(adjusted_ac h hj hv).integral_deriv_eq_sub]
  have hvt : v T = v 0 := by simpa using hv.1 0
  have hy : Y v T = v 0 + T := by rw [Y, hvt, add_comm]
  simp only [adjusted, hy, hj.per (v 0), M, hvt, show Y v 0 = v 0 by simp [Y] ]
  linear_combination h.period (v 0)

/-- The pointwise completion of squares, valid at each differentiability point. -/
theorem calibrated_density (h : Calibration μ T V H W P G) (hj : Smoothing μ T H J)
    (hn : ∀ x, 0 ≤ H x) {x : ℝ} (hv : DifferentiableAt ℝ v x) :
    density μ H (offset μ W J) v x =
      deriv (adjusted μ J G v) x - V (Y v x) + (deriv (Y v) x - P x (Y v x))^2 / 2 := by
  have hy : HasDerivAt (Y v) (1 + deriv v x) x := (hasDerivAt_id' x).fun_add hv.hasDerivAt
  have hg := (h.smooth.differentiable one_ne_zero (x,Y v x)).hasFDerivAt.comp_hasDerivAt x
    ((hasDerivAt_id' x).prodMk hy)
  have hm : HasDerivAt (M μ v) (M μ v x * (μ * deriv v x)) x :=
    (hv.hasDerivAt.const_mul μ).exp
  have hd := (hg.fun_sub (hm.fun_mul ((hj.ode (Y v x)).comp x hy))).deriv
  rw [h.gradient] at hd
  unfold density L adjusted
  rw [hy.deriv, show deriv (fun t => G (t, Y v t) - M μ v t * J (Y v t)) x = _ from hd]
  have hm' : Real.exp (μ * (Y v x - x)) = M μ v x := by simp [M, Y]
  simp only [U, hm', offset, Function.comp_apply]
  linear_combination (M μ v x)^2 / 2 * Real.sq_sqrt (hn (Y v x))


/-- The sequence from §2.3 with its uniform lower-to-upper amplitude ratio. -/
def ComparableSequence (μ T : ℝ) (H D : ℝ → ℝ) : Prop :=
  ∃ (η C : ℝ) (v : ℕ → ℝ → ℝ) (r : ℕ → ℝ), 0 < η ∧ Tendsto r atTop atTop ∧
    (∀ k, Loop T (v k)) ∧ (∀ k x, x ∈ Icc 0 T →
      η * exp (r k) ≤ M μ (v k) x ∧ M μ (v k) x ≤ exp (r k)) ∧
    ∀ k, action μ T H D (v k) ≤ C

/-- A high family is specified by the trajectories of P, with no hypothesis
about the value of either action on them. -/
def HighOrbits (μ T : ℝ) (P : ℝ → ℝ → ℝ) : Prop :=
  ∃ (η : ℝ) (v : ℕ → ℝ → ℝ) (r : ℕ → ℝ), 0 < η ∧ Tendsto r atTop atTop ∧
    (∀ k, Loop T (v k)) ∧ (∀ k x, x ∈ Icc 0 T →
      η * exp (r k) ≤ M μ (v k) x ∧ M μ (v k) x ≤ exp (r k)) ∧
    ∀ k x, deriv (Y (v k)) x = P x (Y (v k) x)

/-- Both comparison estimates, including nonsmooth competitors. -/
theorem comparison (hT : 0 < T) (h : Calibration μ T V H W P G)
    (hj : Smoothing μ T H J) (hn : ∀ x, 0 ≤ H x) (hH : Continuous H)
    (hW : Continuous W) {K : ℝ} (hK : ∀ y, |V y| ≤ K)
    (ho : HighOrbits μ T P) :
    LowerBound μ T H (offset μ W J) ∧ ComparableSequence μ T H (offset μ W J) := by
  have hd : Continuous (offset μ W J) := hW.add (continuous_const.mul hj.smooth.continuous)
  constructor
  · refine ⟨periodValue T G - T*K, fun v hv => ?_⟩
    obtain ⟨_,hl⟩ := hv.2
    have ha := (adjusted_ac h hj hv).intervalIntegrable_deriv
    have hi : IntervalIntegrable (fun _ : ℝ => K) volume 0 T := intervalIntegrable_const
    have he : (fun x => deriv (adjusted μ J G v) x - K) ≤ᵐ[volume]
        density μ H (offset μ W J) v := by
      filter_upwards [hl.ae_differentiableAt_real] with x hx
      rw [calibrated_density h hj hn hx]
      linarith [(abs_le.mp (hK (Y v x))).2, sq_nonneg (deriv (Y v) x - P x (Y v x))]
    have hb := integral_mono_ae hT.le (ha.sub hi) (action_integrable hv hH hd) he
    rw [integral_sub ha hi, adjusted_period h hj hv, intervalIntegral.integral_const, sub_zero,
      smul_eq_mul] at hb
    exact hb
  · obtain ⟨η,v,r,hη,hr,hv,hhigh,horbit⟩ := ho
    refine ⟨η,periodValue T G + T*K,v,r,hη,hr,hv,hhigh,fun k => ?_⟩
    obtain ⟨_,hl⟩ := (hv k).2
    have ha := (adjusted_ac h hj (hv k)).intervalIntegrable_deriv
    have hi : IntervalIntegrable (fun _ : ℝ => K) volume 0 T := intervalIntegrable_const
    have he : density μ H (offset μ W J) (v k) ≤ᵐ[volume]
        (fun x => deriv (adjusted μ J G (v k)) x + K) := by
      filter_upwards [hl.ae_differentiableAt_real] with x hx
      rw [calibrated_density h hj hn hx, horbit k x]
      linarith [(abs_le.mp (hK (Y (v k) x))).1]
    have hb := integral_mono_ae hT.le (action_integrable (hv k) hH hd) (ha.add hi) he
    rw [integral_add ha hi, adjusted_period h hj (hv k), intervalIntegral.integral_const, sub_zero,
      smul_eq_mul] at hb
    exact hb


/-- Construction of the periodic inverse of ∂ + μ by an integrating factor. -/
theorem smoothing_exists (hT : 0 < T) (hm : 0 < μ) (hc : Continuous H)
    (hp : Function.Periodic H T) : ∃ J, Smoothing μ T H J := by
  let g := fun x => Real.exp (μ*x) * Real.sqrt (H x)
  let c := (∫ x in (0:ℝ)..T, g x) / (Real.exp (μ*T) - 1)
  let F := fun x => c + ∫ t in (0:ℝ)..x, g t
  let j := fun x => Real.exp (-(μ*x)) * F x
  have cg : Continuous g := (continuous_const.mul continuous_id').rexp.mul hc.sqrt
  have df (x : ℝ) : HasDerivAt F (g x) x :=
    (integral_hasDerivAt_right (cg.intervalIntegrable 0 x)
      (cg.stronglyMeasurableAtFilter _ _) cg.continuousAt).const_add c
  have dj (x : ℝ) : HasDerivAt j (Real.sqrt (H x) - μ*j x) x := by
    have hd := (((hasDerivAt_id' x).const_mul μ).neg.exp).fun_mul (df x)
    convert hd using 1
    simp only [j, g, Real.exp_neg, Pi.neg_apply]
    field_simp
    ring
  have cj : Continuous j := continuous_iff_continuousAt.mpr fun x => (dj x).continuousAt
  have hc1 : ContDiff ℝ 1 j := by
    rw [contDiff_one_iff_deriv]
    refine ⟨fun x => (dj x).differentiableAt, ?_⟩
    rw [show deriv j = _ from funext fun x => (dj x).deriv]
    exact hc.sqrt.sub (continuous_const.mul cj)
  have hne := sub_ne_zero.mpr (Real.one_lt_exp_iff.mpr (mul_pos hm hT)).ne'
  have hcT : F T = Real.exp (μ*T) * F 0 := by
    simp only [F, c, integral_same, add_zero]
    field_simp
    ring
  have dz (x : ℝ) : HasDerivAt (fun t => F (t+T) - Real.exp (μ*T) * F t) 0 x := by
    have hd := ((df (x+T)).comp x ((hasDerivAt_id' x).add_const T)).fun_sub
      ((df x).const_mul (Real.exp (μ*T)))
    have hh : g (x+T) * 1 - Real.exp (μ*T) * g x = 0 := by
      simp only [g, hp x, mul_add, Real.exp_add]
      ring
    rw [hh] at hd
    exact hd
  refine ⟨j,hc1,?_,dj⟩
  intro x
  have he := is_const_of_deriv_eq_zero (fun t => (dz t).differentiableAt)
    (fun t => (dz t).deriv) x 0
  simp only [zero_add, hcT, sub_self, sub_eq_zero] at he
  simp only [j, he, mul_add, Real.exp_neg, Real.exp_add]
  field_simp

theorem Smoothing.positive (hj : Smoothing μ T H J) (hT : 0 < T) (hm : 0 < μ)
    (hc : Continuous H) (hp : Function.Periodic H T) (hn : ∀ x, 0 ≤ H x) (hne : H ≠ 0)
    (a : ℝ) : 0 < J a := by
  let g := fun x => Real.exp (μ*x) * Real.sqrt (H x)
  have cg : Continuous g := (continuous_const.mul continuous_id').rexp.mul hc.sqrt
  have hd (x : ℝ) : HasDerivAt (fun t => Real.exp (μ*t) * J t) (g x) x := by
    convert (((hasDerivAt_id' x).const_mul μ).exp.fun_mul (hj.ode x)) using 1
    unfold g
    ring
  obtain ⟨x,hx⟩ : ∃ x, H x ≠ 0 := by
    by_contra! h
    exact hne (funext h)
  obtain ⟨n,hn',_⟩ := existsUnique_add_zsmul_mem_Ico hT x a
  have hp' : H (x+n • T) = H x := hp.zsmul n x
  have pos : 0 < ∫ x in a..a+T, g x := by
    refine intervalIntegral.integral_pos (lt_add_of_pos_right _ hT)
      cg.continuousOn (fun t _ => mul_nonneg (Real.exp_pos _).le (Real.sqrt_nonneg _))
      ⟨x+n • T, Ico_subset_Icc_self hn', ?_⟩
    exact mul_pos (Real.exp_pos _) (Real.sqrt_pos.mpr (hp'.symm ▸ (hn x).lt_of_ne hx.symm))
  rw [integral_eq_sub_of_hasDerivAt (fun x _ => hd x) (cg.intervalIntegrable _ _),
    hj.per a, ← sub_mul] at pos
  exact pos_of_mul_pos_right pos (sub_nonneg.mpr
    (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right hT.le) hm.le)))

theorem offset_sum_pos (hj : Smoothing μ T H J) (hT : 0 < T) (hm : 0 < μ)
    (hc : Continuous H) (hp : Function.Periodic H T) (hn : ∀ x, 0 ≤ H x) (hne : H ≠ 0)
    (W : ℝ → ℝ) (a : ℝ) : 0 < offset μ W J a + offset μ (-W) J a := by
  simp only [offset, Pi.neg_apply]
  linarith [mul_pos hm (hj.positive hT hm hc hp hn hne a)]

end PrimePeriod.Rigidity
