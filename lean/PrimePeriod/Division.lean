-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Mathlib

@[expose] public section
/-!
# Fourier division for a variable step (Lemma 4.3)

* `lemma4_3` uses the paper's normalized means and positive rational steps.
  `division` allows arbitrary open sets and signed numerators.
* `resonant_vanishing` reduces the rational step before using the cyclic sum.
  `uniform_division` controls the analytic quotients by the maximum principle.
* `ExpFamily.joint` sums the divided series by an analytic Banach space pairing.
* `input_decay` proves the required exponential bound from joint real analyticity.
  The proof uses the two real shears y ↦ y ± s and a Gaussian weight on a disk.
-/

noncomputable section
open Real MeasureTheory Filter Set Metric
open scoped Topology
namespace PrimePeriod.Division

abbrev τ : ℝ := 2 * π
local instance periodPos : Fact (0 < τ) := ⟨by unfold τ; positivity⟩
abbrev Phase := AddCircle τ

/-- The input of Lemma 4.3 on an open set of steps. -/
structure Regular (S : Set ℝ) (f : ℝ → ℝ → ℝ) : Prop where
  periodic : ∀ t ∈ S, Function.Periodic (fun y => f y t) τ
  analytic : ∀ t ∈ S, ∀ y, AnalyticAt ℝ (Function.uncurry f) (y,t)

/-- The unnormalized sum has the same zeros as the cyclic mean since q > 0.
The numerator is signed so the definition also works outside (0,π). -/
def CyclicZero (S : Set ℝ) (f : ℝ → ℝ → ℝ) : Prop :=
  ∀ (p : ℤ) (q : ℕ), 0 < q → p.natAbs.Coprime q →
    ∀ t ∈ S, t = τ * p / q → ∀ y : ℝ, ∑ j ∈ Finset.range q, f (y + j * t) t = 0

def wave (n : ℤ) (z : ℂ) : ℂ := Complex.exp (Complex.I * n * z)
def divisor (n : ℤ) (z : ℂ) : ℂ := wave n z - 1
def coeff (f : ℝ → ℝ → ℝ) (n : ℤ) (t : ℝ) : ℂ :=
  (1 / τ) • ∫ y in (0:ℝ)..τ, wave (-n) y * (f y t : ℂ)

variable {S : Set ℝ} {f : ℝ → ℝ → ℝ} {t : ℝ} {n : ℤ}

lemma wave_add (n : ℤ) (x y : ℂ) : wave n (x+y) = wave n x * wave n y := by
  simp only [wave, mul_add, Complex.exp_add]

lemma wave_fourier (n : ℤ) (y : ℝ) :
    AddCircle.fourier n (y : Phase) = wave n y := by
  rw [AddCircle.fourier_coe_apply, wave]
  have hp : (π : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  unfold τ
  push_cast
  congr 1
  field_simp

lemma Regular.cont (h : Regular S f) (ht : t ∈ S) : Continuous (fun y => f y t) := by
  refine continuous_iff_continuousAt.mpr fun y => ?_
  exact (h.analytic t ht y).continuousAt.comp (f := fun x => (x,t))
    (continuousAt_id.prodMk_nhds continuousAt_const)

def slice (h : Regular S f) (ht : t ∈ S) : C(Phase, ℂ) :=
  ⟨AddCircle.liftIco τ 0 (fun y => (f y t : ℂ)),
   AddCircle.liftIco_continuous (by simp only [h.periodic t ht 0])
     (Complex.continuous_ofReal.comp (h.cont ht)).continuousOn⟩

lemma slice_apply (h : Regular S f) (ht : t ∈ S) (y : ℝ) :
    slice h ht (y : Phase) = f y t :=
  AddCircle.liftIco_coe_apply_of_periodic (f := fun x => (f x t : ℂ))
    (fun x => congrArg Complex.ofReal (h.periodic t ht x)) 0 y

lemma coeff_interval (h : Regular S f) (ht : t ∈ S) (n : ℤ) (a : ℝ) :
    AddCircle.fourierCoeff (slice h ht) n =
      (1 / τ) • ∫ y in a..a + τ, wave (-n) y * (f y t : ℂ) := by
  rw [AddCircle.fourierCoeff_eq_intervalIntegral _ _ a]
  simp_rw [wave_fourier, slice_apply, smul_eq_mul]

lemma coeff_eq (h : Regular S f) (ht : t ∈ S) :
    AddCircle.fourierCoeff (slice h ht) = fun n => coeff f n t := by
  funext n
  simpa only [zero_add, coeff] using coeff_interval h ht n 0

lemma shear_coeff (h : Regular S f) (hu : t ∈ S) (n : ℤ) (d : ℝ) :
    (1 / τ) • (∫ y in (0:ℝ)..τ, wave (-n) y * (f (y+d) t : ℂ)) =
      wave n d * coeff f n t := by
  have he : coeff f n t = (1/τ) • (∫ y in d..d+τ, wave (-n) y * (f y t : ℂ)) :=
    (congrFun (coeff_eq h hu) n).symm.trans (coeff_interval h hu n d)
  have hi := intervalIntegral.integral_comp_add_right (a := 0) (b := τ)
    (fun y : ℝ => wave (-n) y * (f y t : ℂ)) d
  rw [zero_add, add_comm τ d] at hi
  rw [he, ← hi, mul_smul_comm, ← intervalIntegral.integral_const_mul]
  congr 1
  apply intervalIntegral.integral_congr
  intro x _
  dsimp only
  rw [Complex.ofReal_add, wave_add, ← mul_assoc, mul_left_comm (wave n _)]
  have hw : wave n d * wave (-n) d = 1 := by
    rw [wave, wave, ← Complex.exp_add]
    push_cast
    rw [show Complex.I * (n:ℂ) * d + Complex.I * -(n:ℂ) * d = 0 by ring, Complex.exp_zero]
  rw [hw, mul_one]

lemma coeff_translate (h : Regular S f) (ht : t ∈ S) (hn : divisor n t = 0) (j : ℕ) :
    (1 / τ) • (∫ y in (0:ℝ)..τ, wave (-n) y * (f (y + j*t) t : ℂ)) = coeff f n t := by
  have hw : wave n (↑((j:ℝ)*t) : ℂ) = 1 := by
    have he := sub_eq_zero.mp hn
    unfold wave at *
    push_cast
    rw [show Complex.I * (n : ℂ) * (j * (t:ℂ)) = (j:ℂ) * (Complex.I * n * t) by ring,
      Complex.exp_natCast_mul, he, one_pow]
  rw [shear_coeff h ht, hw, one_mul]

theorem coeff_zero_of_cycle (h : Regular S f) (ht : t ∈ S) (hn : divisor n t = 0)
    {q : ℕ} (hq : 0 < q)
    (hz : ∀ y, ∑ j ∈ Finset.range q, f (y + j*t) t = 0) : coeff f n t = 0 := by
  let g := fun (j : ℕ) (y : ℝ) => wave (-n) y * (f (y + j*t) t : ℂ)
  have hg (j : ℕ) : Continuous (g j) := by
    have hc := h.cont ht
    exact (show Continuous (fun y : ℝ => wave (-n) y) by unfold wave; fun_prop).mul
      (Complex.continuous_ofReal.comp (hc.comp (continuous_id.add continuous_const)))
  have hs (y : ℝ) : ∑ j ∈ Finset.range q, g j y = 0 := by
    simp only [g, ← Finset.mul_sum, ← Complex.ofReal_sum, hz, Complex.ofReal_zero, mul_zero]
  have he : (q:ℂ) * coeff f n t = 0 := calc
    _ = ∑ _j ∈ Finset.range q, coeff f n t := by simp
    _ = ∑ j ∈ Finset.range q, (1/τ) • ∫ y in (0:ℝ)..τ, g j y :=
      Finset.sum_congr rfl fun j _ => (coeff_translate h ht hn j).symm
    _ = 0 := by
      rw [← Finset.smul_sum, ← intervalIntegral.integral_finsetSum
        (fun j _ => (hg j).intervalIntegrable _ _)]
      simp [hs]
  exact (mul_eq_zero.mp he).resolve_left (by exact_mod_cast hq.ne')

/-- Every complex zero is real, with the reduced rational step obtained by
reducing k/n in ℚ. In particular no nonprimitive test is needed. -/
theorem divisor_zero (hn : n ≠ 0) {z : ℂ} (hz : divisor n z = 0) :
    ∃ r : ℚ, z = (↑(τ * (r:ℝ)) : ℂ) := by
  obtain ⟨k, hk⟩ := Complex.exp_eq_one_iff.mp (sub_eq_zero.mp hz)
  refine ⟨(k:ℚ) / n, ?_⟩
  have hnc : (n:ℂ) ≠ 0 := by exact_mod_cast hn
  apply mul_left_cancel₀ (mul_ne_zero Complex.I_ne_zero hnc)
  rw [hk]
  unfold τ
  push_cast
  field_simp

lemma CyclicZero.rational (hz : CyclicZero S f) (r : ℚ) (ht : τ * (r:ℝ) ∈ S) :
    ∀ y, ∑ j ∈ Finset.range r.den, f (y + j*(τ * (r:ℝ))) (τ * (r:ℝ)) = 0 :=
  hz r.num r.den r.den_pos r.reduced _ ht (by rw [Rat.cast_def, mul_div_assoc])

theorem resonant_vanishing (h : Regular S f) (hz : CyclicZero S f) (ht : t ∈ S)
    (hn : n ≠ 0) (hd : divisor n t = 0) : coeff f n t = 0 := by
  obtain ⟨r, hr⟩ := divisor_zero hn hd
  obtain rfl := Complex.ofReal_injective hr
  exact coeff_zero_of_cycle h ht hd r.den_pos (hz.rational r ht)

lemma coeff_continuous (h : Regular S f) (n : ℤ) :
    Continuous (fun u : S => coeff f n u) := by
  have hc : Continuous (fun p : S × ℝ => f p.2 p.1) := by
    refine continuous_iff_continuousAt.mpr fun p => ?_
    exact (h.analytic p.1 p.1.property p.2).continuousAt.comp
      (f := fun q : S × ℝ => (q.2,(q.1:ℝ))) (by fun_prop)
  unfold coeff
  exact Continuous.smul (continuous_const (y := 1 / τ))
    (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
      (f := fun (u : S) y => wave (-n) y * (f y u : ℂ)) (by
        exact (show Continuous (fun p : S × ℝ => wave (-n) p.2) by unfold wave; fun_prop).mul
          (Complex.continuous_ofReal.comp hc)) 0 τ)

theorem mean_zero (hS : IsOpen S) (h : Regular S f) (hz : CyclicZero S f) (ht : t ∈ S) :
    coeff f 0 t = 0 := by
  obtain ⟨x, hx, hxt⟩ := mem_closure_iff_seq_limit.mp
    ((Rat.denseRange_cast (𝕜 := ℝ)) (t/τ))
  have htau := periodPos.out.ne'
  have hy : Tendsto (fun i => τ * x i) atTop (𝓝 t) := by
    simpa [mul_div_cancel₀ _ htau] using hxt.const_mul τ
  have hc : ContinuousOn (coeff f 0) S := continuousOn_iff_continuous_domRestrict.mpr
    (coeff_continuous h 0)
  have he : (fun i => coeff f 0 (τ * x i)) =ᶠ[atTop] fun _ => 0 := by
    filter_upwards [hy.eventually (hS.mem_nhds ht)] with i hi
    obtain ⟨r, hr⟩ := hx i
    rw [← hr] at hi ⊢
    exact coeff_zero_of_cycle h hi (by simp [divisor, wave]) r.den_pos (hz.rational r hi)
  exact tendsto_nhds_unique (((hc.continuousAt (hS.mem_nhds ht)).tendsto.comp hy).congr' he)
    tendsto_const_nhds

lemma divisor_analytic (n : ℤ) (z : ℂ) : AnalyticAt ℂ (divisor n) z := by
  unfold divisor wave
  fun_prop

lemma divisor_simple {z : ℂ} (hz : divisor n z = 0) :
    HasDerivAt (divisor n) (Complex.I * n) z := by
  have hw : Complex.exp (Complex.I * n * z) = 1 := sub_eq_zero.mp hz
  unfold divisor wave
  simpa only [hw, mul_one, one_mul] using
    (((hasDerivAt_id' z).const_mul (Complex.I * n)).cexp.sub_const 1)

/-- At a resonance use the derivative value of the removable quotient. -/
def quotient (n : ℤ) (F : ℂ → ℂ) (z : ℂ) : ℂ :=
  if divisor n z = 0 then deriv F z / (Complex.I * n) else F z / divisor n z

theorem quotient_mul {F : ℂ → ℂ} {z : ℂ} (hv : divisor n z = 0 → F z = 0) :
    divisor n z * quotient n F z = F z := by
  unfold quotient
  split <;> rename_i hd
  · rw [hd, zero_mul, hv hd]
  · exact mul_div_cancel₀ _ hd

theorem quotient_analytic {F : ℂ → ℂ} {z : ℂ} (hn : n ≠ 0) (ha : AnalyticAt ℂ F z)
    (hv : divisor n z = 0 → F z = 0) : AnalyticAt ℂ (quotient n F) z := by
  have hd := divisor_analytic n z
  by_cases hz : divisor n z = 0
  · have he : dslope (divisor n) z z = Complex.I * n := by
      rw [dslope_same, (divisor_simple hz).deriv]
    have hne : dslope (divisor n) z z ≠ 0 := by
      rw [he]; exact mul_ne_zero Complex.I_ne_zero (by exact_mod_cast hn)
    apply ((ha.dslope z).div (hd.dslope z) hne).congr
    filter_upwards [((hd.dslope z).continuousAt.eventually_ne hne)] with w hw
    rw [Pi.div_apply]
    by_cases hwz : w = z
    · subst w; simp only [quotient, ite_eq_left hz, dslope_same, (divisor_simple hz).deriv]
    have h1 : (w-z) * dslope (divisor n) z w = divisor n w := by
      simpa [smul_eq_mul, hz] using sub_smul_dslope (divisor n) z w
    have h2 : (w-z) * dslope F z w = F w := by
      simpa [smul_eq_mul, hv hz] using sub_smul_dslope F z w
    have h3 : divisor n w ≠ 0 := h1 ▸ mul_ne_zero (sub_ne_zero.mpr hwz) hw
    rw [quotient, ite_eq_right h3, ← h1, ← h2, mul_div_mul_left _ _ (sub_ne_zero.mpr hwz)]
  · apply (ha.div hd hz).congr
    filter_upwards [hd.continuousAt.eventually_ne hz] with w hw
    exact (ite_eq_right hw).symm

/-- A single choice of the logarithm tolerance handles points away from zeros
and the boundaries of the small disks in the maximum principle. -/
lemma log_control {r : ℝ} (hr : 0 < r) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ u : ℂ, ‖u-1‖ < ε → ‖Complex.log u‖ < r := by
  have hc := (Complex.hasDerivAt_log Complex.one_mem_slitPlane).continuousAt
  obtain ⟨ε,hε,h⟩ := Metric.continuousAt_iff.mp hc r hr
  exact ⟨ε,hε,fun u hu => by simpa using h (show dist u 1 < ε by rwa [dist_eq_norm])⟩

lemma freq_ge (hn : n ≠ 0) : 1 ≤ ‖Complex.I * n‖ := by
  rw [norm_mul, Complex.norm_I, one_mul, Complex.norm_intCast]
  exact_mod_cast (show (1:ℤ) ≤ |n| from Int.one_le_abs hn)

lemma disk_boundary {c w : ℂ} (hc : divisor n c = 0) {r ε : ℝ} (hr : r < π)
    (he : ∀ u : ℂ, ‖u-1‖ < ε → ‖Complex.log u‖ < r)
    (hw : ‖Complex.I * n‖ * dist w c = r) : ε ≤ ‖divisor n w‖ := by
  let a := Complex.I * n * (w-c)
  have ha : ‖a‖ = r := by rw [← hw, dist_eq_norm, ← norm_mul]
  have him : |a.im| < π := (Complex.abs_im_le_norm a).trans_lt (ha ▸ hr : ‖a‖ < π)
  have hlog : Complex.log (wave n w) = a := by
    have hwave : wave n w = Complex.exp a := by
      have h : wave n c = 1 := sub_eq_zero.mp hc
      rw [← sub_add_cancel w c, wave_add, h, mul_one]
      rfl
    rw [hwave, Complex.log_exp (abs_lt.mp him).1 (abs_lt.mp him).2.le]
  by_contra! hu
  have hl := he (wave n w) hu
  rw [hlog, ha] at hl
  exact lt_irrefl _ hl

/-- Uniform over *all* nonzero modes. Use radius r / |n| with r chosen
small compared with the parameter ball, so even the low modes fit. -/
theorem uniform_division (a : ℂ) {R : ℝ} (hR : 0 < R) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ (n : ℤ), n ≠ 0 → ∀ (F : ℂ → ℂ) (M : ℝ),
      (∀ z ∈ ball a R, AnalyticAt ℂ F z ∧ (divisor n z = 0 → F z = 0) ∧ ‖F z‖ ≤ M) →
      ∀ z ∈ ball a (R/2), ‖quotient n F z‖ ≤ M / ε := by
  let r := min (R/4) (π/2)
  have hr : 0 < r := by unfold r; positivity
  have hrπ : r < π := (min_le_right _ _).trans_lt (by linarith [Real.pi_pos])
  have hrR : r ≤ R/4 := min_le_left _ _
  obtain ⟨ε,hε,he⟩ := log_control hr
  refine ⟨ε,hε,fun n hn F M h z hz => ?_⟩
  have far (w : ℂ) (hw : w ∈ ball a R) (hd : ε ≤ ‖divisor n w‖) :
      ‖quotient n F w‖ ≤ M / ε := by
    rw [le_div_iff₀ hε]
    calc
      _ ≤ ‖quotient n F w‖ * ‖divisor n w‖ := mul_le_mul_of_nonneg_left hd (norm_nonneg _)
      _ = ‖F w‖ := by rw [← norm_mul, mul_comm, quotient_mul (h w hw).2.1]
      _ ≤ M := (h w hw).2.2
  rw [mem_ball] at hz
  by_cases hd : ε ≤ ‖divisor n z‖
  · exact far z (mem_ball.mpr (by linarith)) hd
  let b := Complex.I * n
  have hb : 1 ≤ ‖b‖ := freq_ge hn
  have hb' : 0 < ‖b‖ := by linarith
  have hb0 : b ≠ 0 := norm_pos_iff.mp hb'
  let c := z - Complex.log (wave n z) / b
  have hc : divisor n c = 0 := by
    change Complex.exp (b * (z - Complex.log (wave n z) / b)) - 1 = 0
    rw [mul_sub, mul_div_cancel₀ _ hb0, Complex.exp_sub, Complex.exp_log
      (show wave n z ≠ 0 from Complex.exp_ne_zero _)]
    exact sub_eq_zero.mpr (div_self (Complex.exp_ne_zero _))
  let ρ := r / ‖b‖
  have hp : 0 < ρ := div_pos hr hb'
  have hpr : ρ ≤ r := div_le_self hr.le hb
  have hzc : dist z c < ρ := by
    unfold c ρ
    rw [dist_eq_norm, sub_sub_cancel, norm_div]
    exact div_lt_div_of_pos_right (he _ (lt_of_not_ge hd)) hb'
  have sub : closure (ball c ρ) ⊆ ball a R := by
    rw [closure_ball c hp.ne']
    intro w hw
    rw [mem_closedBall] at hw
    rw [mem_ball]
    linarith [dist_triangle w c a, dist_triangle c z a, dist_comm c z]
  refine Complex.norm_le_of_forall_mem_frontier_norm_le isBounded_ball
    (DifferentiableOn.diffContOnCl ?_) ?_ (subset_closure (mem_ball.mpr hzc))
  · intro w hw
    have h' := h w (sub hw)
    exact (quotient_analytic hn h'.1 h'.2.1).differentiableAt.differentiableWithinAt
  · intro w hw
    apply far w (sub (frontier_subset_closure hw))
    rw [frontier_ball c hp.ne', mem_sphere] at hw
    exact disk_boundary hc hrπ he (by rw [hw]; exact mul_div_cancel₀ _ hb'.ne')

/-- The global real-line coefficients agree with the removable quotients
from every local complex extension. The mean is set to zero. -/
def mode (f : ℝ → ℝ → ℝ) (n : ℤ) (t : ℝ) : ℂ :=
  if n = 0 then 0 else if divisor n t = 0 then deriv (coeff f n) t / (Complex.I * n)
  else coeff f n t / divisor n t

theorem mode_equation (hS : IsOpen S) (h : Regular S f) (hz : CyclicZero S f)
    (ht : t ∈ S) (n : ℤ) : divisor n t * mode f n t = coeff f n t := by
  unfold mode
  split
  · subst n; rw [mul_zero, mean_zero hS h hz ht]
  · rename_i hn
    split
    · rename_i hd; rw [hd, zero_mul, resonant_vanishing h hz ht hn hd]
    · rename_i hd; exact mul_div_cancel₀ _ hd

def decay (δ : ℝ) (n : ℤ) : ℝ := Real.exp (-δ * |(n:ℝ)|)

lemma summable_decay {δ : ℝ} (hδ : 0 < δ) : Summable (decay δ) := by
  have he := summable_geometric_of_lt_one (Real.exp_pos (-δ)).le
    (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hδ))
  rw [summable_int_iff_summable_nat_and_neg]
  constructor <;> simpa [decay, ← Real.exp_natCast_mul, mul_comm] using he

/-- A local holomorphic extension with a common exponential Fourier bound. -/
def ExpFamily (a : ℝ) (g : ℤ → ℝ → ℂ) : Prop :=
  ∃ R δ M : ℝ, 0 < R ∧ 0 < δ ∧ 0 < M ∧ ∃ G : ℤ → ℂ → ℂ,
    (∀ n, ∀ z ∈ ball (a:ℂ) R, AnalyticAt ℂ (G n) z ∧ ‖G n z‖ ≤ M * decay δ n) ∧
    (∀ n, ∀ t : ℝ, (t:ℂ) ∈ ball (a:ℂ) R → G n t = g n t)

theorem divide_family (hS : IsOpen S) (h : Regular S f) (hz : CyclicZero S f)
    (ht : t ∈ S) (hf : ExpFamily t (coeff f)) : ExpFamily t (mode f) := by
  obtain ⟨R,δ,M,hR,hδ,hM,F,hF,hreal⟩ := hf
  obtain ⟨d,hd,hsub⟩ := Metric.isOpen_iff.mp hS t ht
  let r := min d R
  have hr : 0 < r := lt_min hd hR
  have hsmall : ball (t:ℂ) r ⊆ ball (t:ℂ) R := ball_subset_ball (min_le_right _ _)
  have hv (n : ℤ) (hn : n ≠ 0) (z : ℂ) (hz' : z ∈ ball (t:ℂ) r)
      (he : divisor n z = 0) : F n z = 0 := by
    obtain ⟨q,rfl⟩ := divisor_zero hn he
    rw [hreal n _ (hsmall hz')]
    apply resonant_vanishing h hz _ hn he
    apply hsub
    have hb := ball_subset_ball (min_le_left d R) hz'
    simpa only [mem_ball, Complex.isometry_ofReal.dist_eq] using hb
  obtain ⟨ε,hε,hdiv⟩ := uniform_division (t:ℂ) hr
  have hs : ball (t:ℂ) (r/2) ⊆ ball (t:ℂ) r := ball_subset_ball (by linarith)
  refine ⟨r/2,δ,M/ε,by positivity,hδ,by positivity,
    fun n => if n = 0 then fun _ => 0 else quotient n (F n),?_,?_⟩
  · intro n z hz'
    dsimp only
    split
    · exact ⟨analyticAt_const, by rw [norm_zero]; unfold decay; positivity⟩
    · rename_i hn
      refine ⟨quotient_analytic hn (hF n z (hsmall (hs hz'))).1 (hv n hn z (hs hz')), ?_⟩
      rw [div_mul_eq_mul_div]
      exact hdiv n hn (F n) _ (fun w hw =>
        ⟨(hF n w (hsmall hw)).1,hv n hn w hw,(hF n w (hsmall hw)).2⟩) z hz'
  · intro n u hu
    dsimp only [mode]
    split
    · rfl
    · have he : (fun x : ℝ => F n x) =ᶠ[𝓝 u] coeff f n := by
        filter_upwards [Complex.continuous_ofReal.continuousAt.eventually
          (isOpen_ball.mem_nhds (hsmall (hs hu)))] with x hx
        exact hreal n x hx
      have hder := ((hF n u (hsmall (hs hu))).1.differentiableAt.hasDerivAt.comp_ofReal.congr_of_eventuallyEq
        he.symm).deriv
      rw [quotient, hder, hreal n u (hsmall (hs hu))]

lemma ExpFamily.summable {g : ℤ → ℝ → ℂ} (hg : ExpFamily t g) :
    Summable (fun n => g n t) := by
  obtain ⟨R,δ,M,hR,hδ,_,G,hG,he⟩ := hg
  apply Summable.of_norm_bounded ((summable_decay hδ).mul_left M)
  intro n
  rw [← he n t (mem_ball_self hR)]
  exact (hG n t (mem_ball_self hR)).2

lemma wave_norm (n : ℤ) (z : ℂ) : ‖wave n z‖ = Real.exp (-(n:ℝ) * z.im) := by
  simp [wave, Complex.norm_exp, Complex.mul_re, Complex.mul_im]

lemma wave_real_norm (n : ℤ) (y : ℝ) : ‖wave n y‖ = 1 := by simp [wave_norm]

/-! ### Normal convergence and joint analyticity

Factor the series into evaluation of a holomorphic dual-valued function of
phase on a holomorphic Banach-valued function of the parameter. Each uses
half the exponential decay. This only needs the one-variable Weierstrass
theorem, followed by analyticity of a continuous bilinear map. -/

abbrev SeqSpace := BoundedContinuousFunction ℤ ℂ
def unitVec (n : ℤ) : SeqSpace :=
  BoundedContinuousFunction.mkOfBound
    ⟨fun m => if m = n then 1 else 0, continuous_of_discreteTopology⟩ 2 (by
      intro x y
      simp only [ContinuousMap.coe_mk]
      split_ifs <;> norm_num [dist_eq_norm])

lemma unitVec_le (n : ℤ) : ‖unitVec n‖ ≤ 1 := by
  refine (BoundedContinuousFunction.norm_le zero_le_one).mpr fun m => ?_
  change ‖(if m = n then 1 else 0 : ℂ)‖ ≤ 1
  split <;> simp

def ev (n : ℤ) : SeqSpace →L[ℂ] ℂ := BoundedContinuousFunction.evalCLM ℂ n

lemma ev_le (n : ℤ) : ‖ev n‖ ≤ 1 := by
  exact ContinuousLinearMap.opNorm_le_bound _ zero_le_one
    (fun v => by rw [one_mul]; exact v.norm_coe_le_norm n)

def phaseTerm (δ : ℝ) (n : ℤ) (z : ℂ) : SeqSpace →L[ℂ] ℂ :=
  ((decay (δ/2) n : ℂ) * wave n z) • ev n

def stepTerm (δ : ℝ) (G : ℤ → ℂ → ℂ) (n : ℤ) (z : ℂ) : SeqSpace :=
  (G n z / (decay (δ/2) n : ℂ)) • unitVec n

lemma phase_bound {δ : ℝ} (n : ℤ) {z : ℂ} (hz : |z.im| < δ/4) :
    ‖phaseTerm δ n z‖ ≤ decay (δ/4) n := by
  rw [phaseTerm, norm_smul]
  refine (mul_le_of_le_one_right (norm_nonneg _) (ev_le n)).trans ?_
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (show 0 < decay (δ/2) n from Real.exp_pos _), wave_norm]
  unfold decay
  rw [← Real.exp_add, Real.exp_le_exp]
  have hh : -(n:ℝ) * z.im ≤ |(n:ℝ)| * (δ/4) := (le_abs_self (-(n:ℝ) * z.im)).trans (by
    rw [abs_mul, abs_neg]
    exact mul_le_mul_of_nonneg_left hz.le (abs_nonneg _))
  linarith

lemma step_bound {δ M : ℝ} {G : ℤ → ℂ → ℂ} {z : ℂ} (n : ℤ)
    (hg : ‖G n z‖ ≤ M * decay δ n) : ‖stepTerm δ G n z‖ ≤ M * decay (δ/2) n := by
  rw [stepTerm, norm_smul]
  refine (mul_le_of_le_one_right (norm_nonneg _) (unitVec_le n)).trans ?_
  rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (show 0 < decay (δ/2) n from Real.exp_pos _),
    div_le_iff₀ (show 0 < decay (δ/2) n from Real.exp_pos _), mul_assoc]
  unfold decay at *
  rw [← Real.exp_add, show -(δ/2) * |(n:ℝ)| + -(δ/2) * |(n:ℝ)| = -δ * |(n:ℝ)| by ring]
  exact hg

lemma eval_series {δ : ℝ} {G : ℤ → ℂ → ℂ} {z w : ℂ}
    (hp : Summable (fun n => phaseTerm δ n z))
    (hs : Summable (fun n => stepTerm δ G n w)) :
    (∑' n, phaseTerm δ n z) (∑' n, stepTerm δ G n w) =
      ∑' n, wave n z * G n w := by
  rw [← ContinuousLinearMap.apply_apply (𝕜 := ℂ) (Fₗ' := ℂ), ContinuousLinearMap.map_tsum _ hp]
  apply tsum_congr
  intro n
  change ((decay (δ/2) n : ℂ) * wave n z) • ev n (∑' m, stepTerm δ G m w) = _
  rw [ContinuousLinearMap.map_tsum _ hs, tsum_eq_single n]
  · rw [stepTerm, map_smul]
    have hu : ev n (unitVec n) = 1 := by
      change (if n = n then 1 else 0 : ℂ) = 1
      simp
    rw [hu, smul_eq_mul, smul_eq_mul, mul_one]
    have hne : (decay (δ/2) n : ℂ) ≠ 0 := by unfold decay; positivity
    field_simp
  · intro m hm
    rw [stepTerm, map_smul]
    have hu : ev n (unitVec m) = 0 := by
      change (if n = m then 1 else 0 : ℂ) = 0
      simp [Ne.symm hm]
    rw [hu, smul_zero]

def series (g : ℤ → ℝ → ℂ) (y t : ℝ) : ℂ := ∑' n, wave n y * g n t

theorem ExpFamily.joint {g : ℤ → ℝ → ℂ} (hg : ExpFamily t g) (y : ℝ) :
    AnalyticAt ℝ (Function.uncurry (series g)) (y,t) := by
  obtain ⟨R,δ,M,hR,hδ,_,G,hG,he⟩ := hg
  let P (z : ℂ) := ∑' n, phaseTerm δ n z
  let Q (z : ℂ) := ∑' n, stepTerm δ G n z
  have h4 : 0 < δ/4 := by positivity
  have h2 : 0 < δ/2 := by positivity
  have hP : AnalyticAt ℂ P y := by
    have hopen : IsOpen {z : ℂ | |z.im| < δ/4} := isOpen_lt (by fun_prop) continuous_const
    apply DifferentiableOn.analyticAt _ (hopen.mem_nhds (x := (y:ℂ)) (by simpa using h4))
    exact Complex.differentiableOn_tsum_of_summable_norm (summable_decay h4)
      (F := phaseTerm δ) (fun i => by unfold phaseTerm wave; fun_prop) hopen
      (fun i _ hw => phase_bound i hw)
  have hQ : AnalyticAt ℂ Q t := by
    apply DifferentiableOn.analyticAt _ (ball_mem_nhds _ hR)
    refine Complex.differentiableOn_tsum_of_summable_norm ((summable_decay h2).mul_left M)
      (F := stepTerm δ G) ?_ isOpen_ball (fun i w hw => step_bound i (hG i w hw).2)
    intro i w hw
    exact (((hG i w hw).1.differentiableAt.div_const _).smul
      (differentiableAt_const (unitVec i))).differentiableWithinAt
  have hp : AnalyticAt ℝ (fun x : ℝ × ℝ => P x.1) (y,t) :=
    (hP.restrictScalars (𝕜 := ℝ)).comp_of_eq
      ((Complex.ofRealCLM.analyticAt y).comp_of_eq (analyticAt_fst (p := (y,t))) rfl) rfl
  have hq : AnalyticAt ℝ (fun x : ℝ × ℝ => Q x.2) (y,t) :=
    (hQ.restrictScalars (𝕜 := ℝ)).comp_of_eq
      ((Complex.ofRealCLM.analyticAt t).comp_of_eq (analyticAt_snd (p := (y,t))) rfl) rfl
  have hpair := (((ContinuousLinearMap.id ℂ (SeqSpace →L[ℂ] ℂ)).analyticAt_bilinear
    (P y, Q t)).restrictScalars (𝕜 := ℝ)).comp₂ hp hq
  apply hpair.congr
  have hnear : ∀ᶠ x : ℝ × ℝ in 𝓝 (y,t), (x.2 : ℂ) ∈ ball (t:ℂ) R :=
    (Complex.continuous_ofReal.comp continuous_snd).continuousAt.eventually (ball_mem_nhds _ hR)
  filter_upwards [hnear] with x hx
  change P x.1 (Q x.2) = series g x.1 x.2
  have sp : Summable (fun n => phaseTerm δ n x.1) :=
    Summable.of_norm_bounded (summable_decay h4) (fun n => phase_bound n (by simpa using h4))
  have sq : Summable (fun n => stepTerm δ G n x.2) :=
    Summable.of_norm_bounded ((summable_decay h2).mul_left M) (fun n => step_bound n (hG n _ hx).2)
  exact (eval_series sp sq).trans (tsum_congr (fun n => by rw [he n x.2 hx]))

lemma series_periodic (g : ℤ → ℝ → ℂ) (t : ℝ) :
    Function.Periodic (fun y => series g y t) τ := by
  intro y
  unfold series
  apply tsum_congr
  intro n
  rw [← wave_fourier, AddCircle.coe_add_period, wave_fourier]

lemma series_summable {g : ℤ → ℝ → ℂ} (hg : ExpFamily t g) (y : ℝ) :
    Summable (fun n => wave n y * g n t) := by
  apply Summable.of_norm_bounded hg.summable.norm
  intro n
  simp [wave_real_norm]

lemma series_zero {g : ℤ → ℝ → ℂ} (hg : ExpFamily t g) (h0 : g 0 t = 0) :
    ∫ y in (0:ℝ)..τ, series g y t = 0 := by
  have he := congrFun (AddCircle.fourierCoeff_tsum_fourier_smul (T := τ)
    (c := fun n => g n t) hg.summable.norm) 0
  rw [AddCircle.fourierCoeff_eq_intervalIntegral _ _ 0] at he
  simp only [zero_add, neg_zero, AddCircle.fourier_zero, one_mul, wave_fourier,
    smul_eq_mul, h0] at he
  exact (smul_eq_zero.mp he).resolve_left (one_div_ne_zero periodPos.out.ne')

lemma series_eq (h : Regular S f) (ht : t ∈ S) (hf : ExpFamily t (coeff f)) (y : ℝ) :
    series (coeff f) y t = f y t := by
  have hs : Summable (AddCircle.fourierCoeff (slice h ht)) := by
    rw [coeff_eq h ht]; exact hf.summable
  have he := (AddCircle.hasSum_fourier_series_apply_of_summable (f := slice h ht)
    hs (y : Phase)).tsum_eq
  simpa only [series, coeff_eq h ht, smul_eq_mul, wave_fourier, slice_apply, mul_comm] using he

lemma series_equation (hS : IsOpen S) (h : Regular S f) (hz : CyclicZero S f) (ht : t ∈ S)
    (hf : ExpFamily t (coeff f)) (y : ℝ) :
    series (mode f) (y+t) t - series (mode f) y t = f y t := by
  have hg := divide_family hS h hz ht hf
  rw [← series_eq h ht hf y, series, series, series, ← (series_summable hg _).tsum_sub
    (series_summable hg _)]
  apply tsum_congr
  intro n
  rw [Complex.ofReal_add, wave_add, ← mode_equation hS h hz ht n, divisor]
  ring

/-- The real solution is obtained by taking the real part of the normal sum. -/
def solution (f : ℝ → ℝ → ℝ) (y t : ℝ) := (series (mode f) y t).re

theorem solve_of_expFamily (hS : IsOpen S) (h : Regular S f) (hz : CyclicZero S f)
    (hf : ∀ t ∈ S, ExpFamily t (coeff f)) :
    Regular S (solution f) ∧
      (∀ t ∈ S, ∫ y in (0:ℝ)..τ, solution f y t = 0) ∧
      ∀ t ∈ S, ∀ y, solution f (y+t) t - solution f y t = f y t := by
  have hg (t : ℝ) (ht : t ∈ S) := divide_family hS h hz ht (hf t ht)
  refine ⟨⟨fun t _ y => congrArg Complex.re (series_periodic (mode f) t y),
    fun t ht y => (Complex.reCLM.analyticAt _).comp ((hg t ht).joint y)⟩, ?_, ?_⟩
  · intro t ht
    have hc : Continuous (fun y => series (mode f) y t) := by
      refine continuous_iff_continuousAt.mpr fun y => ?_
      exact ((hg t ht).joint y).continuousAt.comp (f := fun x => (x,t))
        (continuousAt_id.prodMk_nhds continuousAt_const)
    change (∫ y in (0:ℝ)..τ, Complex.reCLM (series (mode f) y t)) = 0
    rw [Complex.reCLM.intervalIntegral_comp_comm (hc.intervalIntegrable _ _),
      series_zero (hg t ht) (by simp [mode]), map_zero]
  · intro t ht y
    exact congrArg Complex.re (series_equation hS h hz ht (hf t ht) y)

/-! ### Analyticity of the input Fourier integrals

Only the parameter of an integral is complexified here. Work on short
phase segments, integrate each homogeneous polynomial explicitly, then
join segments by connectedness. The bound is independent of the frequency
because all the Fourier waves are evaluated on the real axis. -/

abbrev Taylor := FormalMultilinearSeries ℝ (ℝ × ℝ) ℝ

def axis (i : Bool) : ℝ × ℝ := if i then (1,0) else (0,1)

def monomial {k : ℕ} (σ : Fin k → Bool) (x z : ℂ) : ℂ :=
  (∏ i, if σ i then x else 1) * (∏ i, if σ i then 1 else z)

def homogeneous (p : Taylor) (k : ℕ) (x z : ℂ) : ℂ :=
  ∑ σ : Fin k → Bool, monomial σ x z * ↑(p k (fun i => axis (σ i)))

lemma monomial_eq {k : ℕ} (σ : Fin k → Bool) (x z : ℂ) :
    monomial σ x z = ∏ i, if σ i then x else z := by
  rw [monomial, ← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro i _
  cases σ i <;> simp

lemma homogeneous_real (p : Taylor) (k : ℕ) (x s : ℝ) :
    homogeneous p k x s = (p k (fun _ => (x,s)) : ℂ) := by
  let u := fun b : Bool => if b then x else s
  have he : (x,s) = ∑ b : Bool, u b • axis b := by
    ext <;> simp [u, axis]
  rw [he, (p k).map_sum (fun (_ : Fin k) b => u b • axis b), Complex.ofReal_sum]
  apply Finset.sum_congr rfl
  intro σ _
  rw [(p k).map_smul_univ (fun i => u (σ i)) (fun i => axis (σ i)), smul_eq_mul,
    Complex.ofReal_mul, Complex.ofReal_prod, monomial_eq]
  simp [u, apply_ite Complex.ofReal]

lemma homogeneous_bound (p : Taylor) (k : ℕ) {x z : ℂ} {r : ℝ}
    (hx : ‖x‖ ≤ r/2) (hz : ‖z‖ ≤ r/2) :
    ‖homogeneous p k x z‖ ≤ ‖p k‖ * r ^ k := by
  have hr : 0 ≤ r/2 := (norm_nonneg _).trans hx
  refine (norm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ _σ : Fin k → Bool, (r/2)^k * ‖p k‖ := by
      apply Finset.sum_le_sum
      intro σ _
      rw [norm_mul, Complex.norm_real, monomial_eq, norm_prod]
      apply mul_le_mul _ _ (norm_nonneg _) (by positivity)
      · have hl : (∏ i, ‖if σ i then x else z‖) ≤ ∏ _i : Fin k, r/2 :=
          Finset.prod_le_prod₀ (fun i _ => norm_nonneg _) (fun i _ => by split <;> assumption)
        simpa only [Finset.prod_const, Finset.card_univ, Fintype.card_fin] using hl
      · refine ((p k).le_opNorm _).trans ?_
        have ha (b : Bool) : ‖axis b‖ = 1 := by cases b <;> simp [axis, Prod.norm_def]
        simp [ha]
    _ = ‖p k‖ * r ^ k := by
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_bool,
        Fintype.card_fin, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat]
      rw [← mul_assoc, ← mul_pow, mul_div_cancel₀ _ (by norm_num : (2:ℝ) ≠ 0), mul_comm]

def piece (p : Taylor) (a b : ℝ) (n : ℤ) (k : ℕ) (z : ℂ) :=
  ∫ x in a..b, wave (-n) x * homogeneous p k (↑(x-a)) z

lemma first_prod_cont {k : ℕ} (a : ℝ) (σ : Fin k → Bool) :
    Continuous (fun x : ℝ => ∏ i, if σ i then (↑(x-a) : ℂ) else 1) := by
  refine continuous_finsetProd _ (f := fun i x => if σ i then (↑(x-a) : ℂ) else 1) ?_
  intro i _
  by_cases hi : σ i = true <;> simp [hi] <;> fun_prop

lemma piece_integrand_cont (p : Taylor) (a : ℝ) (n : ℤ) (k : ℕ) (z : ℂ) :
    Continuous (fun x : ℝ => wave (-n) x * homogeneous p k (↑(x-a)) z) := by
  refine Continuous.mul (by unfold wave; fun_prop) ?_
  unfold homogeneous
  refine continuous_finsetSum _ ?_
  intro σ _
  exact ((first_prod_cont a σ).mul continuous_const).mul continuous_const

lemma piece_diff (p : Taylor) (a b : ℝ) (n : ℤ) (k : ℕ) :
    Differentiable ℂ (piece p a b n k) := by
  let u (σ : Fin k → Bool) (x : ℝ) :=
    wave (-n) x * (∏ i, if σ i then (↑(x-a):ℂ) else 1) * ↑(p k (fun i => axis (σ i)))
  let v (σ : Fin k → Bool) (z : ℂ) := ∏ i, if σ i then (1:ℂ) else z
  have hu (σ : Fin k → Bool) : Continuous (u σ) := by
    exact ((show Continuous (fun x : ℝ => wave (-n) x) by unfold wave; fun_prop).mul
      (first_prod_cont a σ)).mul continuous_const
  have hv (σ : Fin k → Bool) : Differentiable ℂ (v σ) := by
    unfold v
    refine Differentiable.fun_finsetProd (f := fun i z => if σ i then (1:ℂ) else z) ?_
    intro i _
    by_cases hi : σ i = true <;> simp [hi]
  have he : piece p a b n k = fun z => ∑ σ, (∫ x in a..b, u σ x) * v σ z := by
    funext z
    simp_rw [← intervalIntegral.integral_mul_const]
    rw [← intervalIntegral.integral_finsetSum (f := fun σ x => u σ x * v σ z)
      (fun σ _ => ((hu σ).mul continuous_const).intervalIntegrable _ _)]
    unfold piece
    apply intervalIntegral.integral_congr
    intro x _
    dsimp only [homogeneous]
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro σ _
    unfold u v monomial
    ring
  rw [he]
  exact Differentiable.fun_sum (fun σ _ => (hv σ).const_mul _)

lemma interval_tsum_bounded {a b : ℝ} {F : ℕ → ℝ → ℂ} {u : ℕ → ℝ} (hu : Summable u)
    (hc : ∀ k, Continuous (F k))
    (hb : ∀ k x, x ∈ uIcc a b → ‖F k x‖ ≤ u k) :
    ∑' k, (∫ x in a..b, F k x) = ∫ x in a..b, ∑' k, F k x := by
  have hi (k : ℕ) : Integrable (F k) (volume.restrict (uIoc a b)) :=
    ((hc k).intervalIntegrable _ _).def'
  have hs : Summable (fun k => ∫ x in uIoc a b, ‖F k x‖) := by
    refine Summable.of_norm_bounded (hu.mul_right |b-a|) ?_
    intro k
    rw [← intervalIntegral.norm_integral_eq_norm_integral_uIoc]
    apply intervalIntegral.norm_integral_le_of_norm_le_const
    intro x hx
    rw [norm_norm]
    exact hb k x (uIoc_subset_uIcc hx)
  simp_rw [intervalIntegral.intervalIntegral_eq_integral_uIoc, tsum_const_smul'',
    integral_tsum_of_summable_integral_norm hi hs]

/-- Local bounded extensions with a common radius. No decay in n is used here. -/
def BoundedFamily (g : ℤ → ℝ → ℂ) : Prop :=
  ∃ r M : ℝ, 0 < r ∧ 0 < M ∧ ∃ G : ℤ → ℂ → ℂ,
    (∀ n, ∀ z ∈ ball (0:ℂ) r, AnalyticAt ℂ (G n) z ∧ ‖G n z‖ ≤ M) ∧
    (∀ n, ∀ s : ℝ, |s| < r → G n s = g n s)

def segment (f : ℝ → ℝ → ℝ) (a b : ℝ) (n : ℤ) (s : ℝ) : ℂ :=
  ∫ x in a..b, wave (-n) x * ↑(f x s)

lemma local_segment {a : ℝ} (ha : AnalyticAt ℝ (Function.uncurry f) (a,0)) :
    ∀ᶠ b in 𝓝 a, BoundedFamily (segment f a b) := by
  obtain ⟨p,R,hp⟩ := ha
  obtain ⟨r,hr,hrR⟩ := ENNReal.lt_iff_exists_nnreal_btwn.mp hp.r_pos
  have hr' : 0 < (r:ℝ) := NNReal.coe_pos.mpr (ENNReal.coe_pos.mp hr)
  have hr2 : 0 < (r:ℝ)/2 := half_pos hr'
  have hsum := p.summable_norm_mul_pow (hrR.trans_le hp.r_le)
  filter_upwards [ball_mem_nhds a hr2] with b hb
  have hxb (x : ℝ) (hx : x ∈ uIcc a b) : ‖x-a‖ < (r:ℝ)/2 := by
    rw [← dist_eq_norm]
    exact (convex_ball a _).ordConnected.uIcc_subset (mem_ball_self hr2) hb hx
  let U (k : ℕ) := ‖p k‖ * (r:ℝ)^k * |b-a|
  have hU : Summable U := hsum.mul_right |b-a|
  have hB (n : ℤ) (z : ℂ) (hz : ‖z‖ < (r:ℝ)/2) (k : ℕ) (x : ℝ)
      (hx : x ∈ uIcc a b) :
      ‖wave (-n) x * homogeneous p k (↑(x-a)) z‖ ≤ ‖p k‖ * (r:ℝ)^k := by
    rw [norm_mul, wave_real_norm, one_mul]
    exact homogeneous_bound p k (by rw [Complex.norm_real]; exact (hxb x hx).le) hz.le
  have hbound (k : ℕ) (n : ℤ) (z : ℂ) (hz : z ∈ ball (0:ℂ) ((r:ℝ)/2)) :
      ‖piece p a b n k z‖ ≤ U k := by
    apply intervalIntegral.norm_integral_le_of_norm_le_const
    exact fun x hx => hB n z (by simpa [mem_ball] using hz) k x (uIoc_subset_uIcc hx)
  refine ⟨(r:ℝ)/2, (∑' k, U k) + 1, hr2, by
    have : 0 ≤ ∑' k, U k := tsum_nonneg (fun i => by unfold U; positivity)
    linarith, fun n z => ∑' k, piece p a b n k z, ?_, ?_⟩
  · intro n z hz
    constructor
    · exact (Complex.differentiableOn_tsum_of_summable_norm hU
        (fun k => (piece_diff p a b n k).differentiableOn) isOpen_ball
        (fun k w hw => hbound k n w hw)).analyticAt (isOpen_ball.mem_nhds hz)
    · have hs := Summable.of_nonneg_of_le (fun k => norm_nonneg _) (fun k => hbound k n z hz) hU
      exact (norm_tsum_le_tsum_norm hs).trans ((hs.tsum_le_tsum
        (fun k => hbound k n z hz) hU).trans (le_add_of_nonneg_right zero_le_one))
  · intro n s hs
    have hs' : ‖(s:ℂ)‖ < (r:ℝ)/2 := by simpa using hs
    dsimp only [piece, segment]
    rw [interval_tsum_bounded hsum (fun k => piece_integrand_cont p a n k s) (hB n s hs')]
    apply intervalIntegral.integral_congr
    intro x hx
    have hm : (x-a,s) ∈ eball (0 : ℝ × ℝ) R := by
      rw [mem_eball, edist_dist, dist_zero_right]
      refine lt_trans ?_ hrR
      rw [← ENNReal.ofReal_coe_nnreal, ENNReal.ofReal_lt_ofReal_iff hr', Prod.norm_def]
      exact max_lt ((hxb x hx).trans (half_lt_self hr'))
        (by rw [Real.norm_eq_abs]; exact hs.trans (half_lt_self hr'))
    have hh := (Complex.hasSum_ofReal.mpr (hp.hasSum hm)).mul_left (wave (-n) x)
    simpa only [homogeneous_real, Prod.mk_add_mk, add_sub_cancel, zero_add, Function.uncurry] using hh.tsum_eq

lemma segment_extension (hS : IsOpen S) (h : Regular S f) (ht : (0:ℝ) ∈ S)
    (a b : ℝ) : BoundedFamily (segment f a b) := by
  refine isPreconnected_univ.induction₂ (fun x y => BoundedFamily (segment f x y))
    ?_ ?_ ?_ (mem_univ a) (mem_univ b)
  · intro x _
    simpa only [nhdsWithin_univ] using local_segment (h.analytic 0 ht x)
  · intro x y z _ _ _ hxy hyz
    obtain ⟨r,M,hr,hM,F,hF,hFr⟩ := hxy
    obtain ⟨d,N,hd,hN,G,hG,hGr⟩ := hyz
    obtain ⟨e,he,heS⟩ := Metric.isOpen_iff.mp hS 0 ht
    refine ⟨min (min r d) e, M+N, by positivity, by positivity,
      fun n w => F n w + G n w, ?_, ?_⟩
    · intro n w hw
      obtain ⟨hw',_⟩ := lt_min_iff.mp (mem_ball.mp hw)
      obtain ⟨h1,h2⟩ := lt_min_iff.mp hw'
      have h1' := hF n w (mem_ball.mpr h1)
      have h2' := hG n w (mem_ball.mpr h2)
      exact ⟨h1'.1.add h2'.1, (norm_add_le _ _).trans (add_le_add h1'.2 h2'.2)⟩
    · intro n s hs
      obtain ⟨hs',h3⟩ := lt_min_iff.mp hs
      obtain ⟨h1,h2⟩ := lt_min_iff.mp hs'
      have hc := h.cont (heS (show s ∈ ball (0:ℝ) e by simpa [mem_ball] using h3))
      have hh : Continuous (fun w : ℝ => wave (-n) w * ↑(f w s)) :=
        (show Continuous (fun w : ℝ => wave (-n) w) by unfold wave; fun_prop).mul
          (Complex.continuous_ofReal.comp hc)
      dsimp only
      rw [hFr _ _ h1,hGr _ _ h2]
      exact intervalIntegral.integral_add_adjacent_intervals
        (hh.intervalIntegrable _ _) (hh.intervalIntegrable _ _)
  · intro x y _ _ hxy
    obtain ⟨r,M,hr,hM,F,hF,hFr⟩ := hxy
    refine ⟨r,M,hr,hM,fun n w => -F n w, ?_, ?_⟩
    · intro n w hw
      exact ⟨(hF n w hw).1.neg, by rw [norm_neg]; exact (hF n w hw).2⟩
    · intro n s hs
      dsimp only
      rw [hFr _ _ hs, segment, segment, intervalIntegral.integral_symm x y]

/-- Lift f along a real shear. The complex wave from translation will
provide exponential decay on each horizontal side of the disk. -/
def shear (f : ℝ → ℝ → ℝ) (t c : ℝ) (y s : ℝ) := f (y + c*s) (t+s)

lemma shear_regular (h : Regular S f) (t c : ℝ) :
    Regular {s : ℝ | t+s ∈ S} (shear f t c) := by
  constructor
  · intro s hs y
    dsimp only [shear]
    rw [add_right_comm]
    exact h.periodic _ hs _
  · intro s hs y
    exact (h.analytic _ hs (y + c*s)).comp_of_eq
      (f := fun p : ℝ × ℝ => (p.1 + c*p.2,t+p.2)) ((analyticAt_fst.add
        (analyticAt_const.mul analyticAt_snd)).prod (analyticAt_const.add analyticAt_snd)) rfl

lemma bounded_shear (hS : IsOpen S) (h : Regular S f) (ht : t ∈ S) (c : ℝ) :
    BoundedFamily (fun n s => wave n (↑(c*s : ℝ)) * coeff f n (t+s)) := by
  let V := {s : ℝ | t+s ∈ S}
  have hV : IsOpen V := hS.preimage (show Continuous (fun s => t+s) by fun_prop)
  have h0 : (0:ℝ) ∈ V := by simpa [V] using ht
  obtain ⟨d,hd,hsub⟩ := Metric.isOpen_iff.mp hV 0 h0
  obtain ⟨r,M,hr,hM,G,hG,hGr⟩ := segment_extension hV (shear_regular h t c) h0 0 τ
  have htau := periodPos.out
  refine ⟨min r d, (1/τ)*M, lt_min hr hd, by positivity, fun n z => (1/τ) • G n z, ?_, ?_⟩
  · intro n z hz
    have hw := hG n z (ball_subset_ball (min_le_left r d) hz)
    constructor
    · simp only [Complex.real_smul]
      exact analyticAt_const.mul hw.1
    · dsimp only
      rw [norm_smul,Real.norm_eq_abs,abs_of_pos (by positivity : 0 < 1/τ)]
      exact mul_le_mul_of_nonneg_left hw.2 (by positivity)
  · intro n s hs
    dsimp only
    obtain ⟨h1,h2⟩ := lt_min_iff.mp hs
    rw [hGr n s h1]
    exact shear_coeff h (hsub (show s ∈ ball (0:ℝ) d by simpa [mem_ball] using h2)) n _

/-- Identity theorem with real data on a diameter. -/
lemma diameter_unique {r : ℝ} (hr : 0 < r) {F G : ℂ → ℂ}
    (hF : AnalyticOnNhd ℂ F (ball 0 r)) (hG : AnalyticOnNhd ℂ G (ball 0 r))
    (he : ∀ s : ℝ, |s| < r → F s = G s) : EqOn F G (ball 0 r) := by
  refine hF.eqOn_of_preconnected_of_frequently_eq hG (convex_ball _ _).isPreconnected
    (mem_ball_self hr) ?_
  have hc : Tendsto Complex.ofReal (𝓝[≠] (0:ℝ)) (𝓝[≠] (0:ℂ)) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
    · simpa only [Complex.ofReal_zero] using
        (Complex.continuous_ofReal.tendsto 0).mono_left (nhdsWithin_le_nhds (s := {(0:ℝ)}ᶜ))
    · filter_upwards [self_mem_nhdsWithin] with s hs
      exact Complex.ofReal_ne_zero.mpr hs
  apply hc.frequently
  apply Filter.Eventually.frequently
  filter_upwards [mem_nhdsWithin_of_mem_nhds (ball_mem_nhds (0:ℝ) hr)] with s hs
  exact he s (by simpa [mem_ball] using hs)

lemma wave_analytic (n : ℤ) (z : ℂ) : AnalyticAt ℂ (wave n) z := by
  unfold wave
  fun_prop

lemma wave_inv (n : ℤ) (z : ℂ) : wave n z * wave n (-z) = 1 := by
  rw [← wave_add, add_neg_cancel]
  simp [wave]

/-- Shears of slopes +1 and -1 give complementary half-plane bounds for
the same holomorphic continuation. -/
theorem vertical_estimate (hS : IsOpen S) (h : Regular S f) (ht : t ∈ S) :
    ∃ r M : ℝ, 0 < r ∧ 0 < M ∧ ∃ F : ℤ → ℂ → ℂ,
      (∀ n, ∀ z ∈ ball (0:ℂ) r, AnalyticAt ℂ (F n) z ∧
        ‖F n z‖ ≤ M * Real.exp (-|(n:ℝ)| * |z.im|)) ∧
      (∀ n, ∀ s : ℝ, |s| < r → F n s = coeff f n (t+s)) := by
  obtain ⟨r,M,hr,hM,P,hP,hPr⟩ := bounded_shear hS h ht 1
  obtain ⟨d,N,hd,hN,Q,hQ,hQr⟩ := bounded_shear hS h ht (-1)
  dsimp only at hPr hQr
  let F := fun n z => wave n (-z) * P n z
  let U := ball (0:ℂ) (min r d)
  have hU : U ⊆ ball (0:ℂ) r := ball_subset_ball (min_le_left _ _)
  have hV : U ⊆ ball (0:ℂ) d := ball_subset_ball (min_le_right _ _)
  have hF (n : ℤ) : AnalyticOnNhd ℂ (F n) U :=
    fun z hz => (show AnalyticAt ℂ (fun z => wave n (-z)) z by unfold wave; fun_prop).mul
      (hP n z (hU hz)).1
  have hFr (n : ℤ) (s : ℝ) (hs : |s| < min r d) : F n s = coeff f n (t+s) := by
    unfold F
    rw [hPr n s (lt_min_iff.mp hs).1, one_mul, ← mul_assoc, mul_comm (wave n _), wave_inv, one_mul]
  refine ⟨min r d,max M N,lt_min hr hd,lt_max_of_lt_left hM,F, ?_, hFr⟩
  intro n z hz
  refine ⟨hF n z hz, ?_⟩
  have he : EqOn (F n) (fun w => wave n w * Q n w) U := by
    refine diameter_unique (lt_min hr hd) (hF n)
      (fun w hw => (wave_analytic n w).mul (hQ n w (hV hw)).1) ?_
    intro s hs
    rw [hFr n s hs, hQr n s (lt_min_iff.mp hs).2, neg_one_mul, Complex.ofReal_neg, ← mul_assoc,
      wave_inv, one_mul]
  rw [neg_mul, ← abs_mul]
  rcases le_total 0 ((n:ℝ) * z.im) with hpos|hneg
  · rw [he hz, norm_mul, wave_norm, neg_mul, abs_of_nonneg hpos, mul_comm]
    exact mul_le_mul_of_nonneg_right ((hQ n z (hV hz)).2.trans (le_max_right _ _))
      (Real.exp_pos _).le
  · unfold F
    rw [norm_mul, wave_norm, Complex.neg_im, neg_mul_neg, abs_of_nonpos hneg, neg_neg, mul_comm]
    exact mul_le_mul_of_nonneg_right ((hP n z (hU hz)).2.trans (le_max_left _ _))
      (Real.exp_pos _).le

/-- Multiplication by an entire Gaussian turns decay in the imaginary
direction into a bound on a full circle, including its real points. -/
def weight (b : ℝ) (z : ℂ) := Complex.exp (-(b:ℂ) * (z*z))

lemma weight_norm (b : ℝ) (z : ℂ) :
    ‖weight b z‖ = Real.exp (b * (2 * z.im^2 - ‖z‖^2)) := by
  rw [weight, Complex.norm_exp]
  congr 1
  simp only [Complex.mul_re, Complex.neg_re, Complex.ofReal_re, Complex.neg_im,
    Complex.ofReal_im, neg_zero, zero_mul, sub_zero, Complex.sq_norm, Complex.normSq_apply]
  ring

theorem interior_decay {F : ℂ → ℂ} {m M R : ℝ} (hm : 0 ≤ m) (hM : 0 ≤ M)
    (hR : 0 < R) (hF : ∀ z ∈ closedBall (0:ℂ) R, AnalyticAt ℂ F z ∧
      ‖F z‖ ≤ M * Real.exp (-m * |z.im|)) {z : ℂ} (hz : ‖z‖ < R/2) :
    ‖F z‖ ≤ M * Real.exp (-(R/4) * m) := by
  let b := m / (2*R)
  have hb : 0 ≤ b := by unfold b; positivity
  have hbm : b * (2*R) = m := div_mul_cancel₀ _ (by positivity)
  have hbound (w : ℂ) (hw : w ∈ sphere (0:ℂ) R) :
      ‖F w * weight b w‖ ≤ M * Real.exp (-b * R^2) := by
    have hw' : ‖w‖ = R := by simpa [mem_sphere] using hw
    rw [norm_mul, weight_norm, hw']
    refine (mul_le_mul_of_nonneg_right (hF w (sphere_subset_closedBall hw)).2
      (Real.exp_pos _).le).trans ?_
    rw [mul_assoc, ← Real.exp_add]
    apply mul_le_mul_of_nonneg_left _ hM
    rw [Real.exp_le_exp]
    have h1 := mul_le_mul_of_nonneg_right ((Complex.abs_im_le_norm w).trans_eq hw')
      (abs_nonneg w.im)
    rw [← sq, sq_abs] at h1
    rw [← hbm]
    linarith [mul_le_mul_of_nonneg_left h1 hb]
  have hmax : ‖F z * weight b z‖ ≤ M * Real.exp (-b * R^2) := by
    refine Complex.norm_le_of_forall_mem_frontier_norm_le (f := fun w => F w * weight b w)
      (U := ball (0:ℂ) R) isBounded_ball (DifferentiableOn.diffContOnCl ?_) ?_ ?_
    · rw [closure_ball _ hR.ne']
      intro w hw
      exact ((hF w hw).1.differentiableAt.mul
        (show DifferentiableAt ℂ (weight b) w by unfold weight; fun_prop)).differentiableWithinAt
    · rw [frontier_ball _ hR.ne']
      exact hbound
    · rw [closure_ball _ hR.ne', mem_closedBall, dist_zero_right]
      linarith
  rw [norm_mul, weight_norm] at hmax
  apply le_of_mul_le_mul_right _ (Real.exp_pos (b * (2*z.im^2 - ‖z‖^2)))
  refine hmax.trans ?_
  rw [mul_assoc, ← Real.exp_add]
  apply mul_le_mul_of_nonneg_left _ hM
  rw [Real.exp_le_exp, ← hbm]
  have hs : ‖z‖^2 ≤ R^2/4 := by nlinarith [norm_nonneg z]
  linarith [mul_le_mul_of_nonneg_left hs hb, mul_nonneg hb (sq_nonneg z.im),
    mul_nonneg hb (sq_nonneg R)]

theorem input_decay (hS : IsOpen S) (h : Regular S f) (ht : t ∈ S) :
    ExpFamily t (coeff f) := by
  obtain ⟨r,M,hr,hM,F,hF,hFr⟩ := vertical_estimate hS h ht
  let R := r/2
  have hR : 0 < R := half_pos hr
  have hsmall : closedBall (0:ℂ) R ⊆ ball (0:ℂ) r :=
    closedBall_subset_ball (half_lt_self hr)
  refine ⟨R/2,R/4,M,by positivity,by positivity,hM,fun n z => F n (z-t), ?_, ?_⟩
  · intro n z hz
    rw [mem_ball,dist_eq_norm] at hz
    have hw : z - (t:ℂ) ∈ closedBall (0:ℂ) R := by
      rw [mem_closedBall,dist_zero_right]
      exact (hz.trans (half_lt_self hR)).le
    refine ⟨(hF n _ (hsmall hw)).1.comp (f := fun w => w-(t:ℂ)) (by fun_prop), ?_⟩
    exact interior_decay (abs_nonneg (n:ℝ)) hM.le hR (fun w hw => hF n w (hsmall hw)) hz
  · intro n s hs
    have hs' : |s-t| < R/2 := by
      rwa [mem_ball, Complex.isometry_ofReal.dist_eq, Real.dist_eq] at hs
    dsimp only
    rw [← Complex.ofReal_sub, hFr n (s-t)
      ((hs'.trans (half_lt_self hR)).trans (half_lt_self hr)), add_sub_cancel]

/-- Lemma 4.3. For every open set of steps, a jointly real analytic periodic
function with zero cyclic means at the primitive rational steps has a jointly
real analytic, periodic, mean-zero primitive for the step difference. -/
theorem division (hS : IsOpen S) (h : Regular S f) (hz : CyclicZero S f) :
    ∃ v : ℝ → ℝ → ℝ, Regular S v ∧
      (∀ t ∈ S, ∫ y in (0:ℝ)..τ, v y t = 0) ∧
      ∀ t ∈ S, ∀ y, v (y+t) t - v y t = f y t :=
  ⟨solution f, solve_of_expFamily hS h hz (fun _ => input_decay hS h)⟩

/-- The analytic extension and decay of the actual divided coefficients. -/
theorem mode_decay (hS : IsOpen S) (h : Regular S f) (hz : CyclicZero S f) (ht : t ∈ S) :
    ExpFamily t (mode f) :=
  divide_family hS h hz ht (input_decay hS h ht)

theorem mode_analytic (hS : IsOpen S) (h : Regular S f) (hz : CyclicZero S f) (ht : t ∈ S)
    (n : ℤ) : AnalyticAt ℝ (mode f n) t := by
  obtain ⟨R,_,_,hR,_,_,G,hG,he⟩ := mode_decay hS h hz ht
  have ha := (hG n t (mem_ball_self hR)).1.restrictScalars (𝕜 := ℝ)
  apply (ha.comp (Complex.ofRealCLM.analyticAt t)).congr
  filter_upwards [Complex.continuous_ofReal.continuousAt.eventually
    (ball_mem_nhds (t:ℂ) hR)] with u hu
  exact he n u hu

/-- A single cyclic-mean identity annihilates all multiples of its period,
including the zero mode. -/
theorem coeff_zero_of_dvd (h : Regular S f) (ht : t ∈ S) {p q : ℕ} (hq : 0 < q)
    (hstep : t = 2 * π * p / q)
    (hz : ∀ y : ℝ, (1 / (q:ℝ)) * ∑ j ∈ Finset.range q, f (y+j*t) t = 0)
    (hn : (q:ℤ) ∣ n) : coeff f n t = 0 := by
  have hq' : (q:ℂ) ≠ 0 := by exact_mod_cast hq.ne'
  refine coeff_zero_of_cycle h ht ?_ hq (fun y =>
    (mul_eq_zero.mp (hz y)).resolve_left (one_div_ne_zero (by exact_mod_cast hq.ne')))
  obtain ⟨k,rfl⟩ := hn
  apply sub_eq_zero.mpr
  apply Complex.exp_eq_one_iff.mpr
  refine ⟨k*p, ?_⟩
  rw [hstep]
  push_cast
  field_simp

/-- Convert the normalized test on reduced positive steps into the signed
form used internally. On (0,π), the sign is forced by membership in S. -/
lemma cyclicZero_of_mean (hi : S ⊆ Ioo 0 π)
    (hz : ∀ p q : ℕ, 0 < q → Nat.Coprime p q → 2*π*p/q ∈ S → ∀ y : ℝ,
      (1 / (q:ℝ)) * ∑ j ∈ Finset.range q, f (y + j * (2*π*p/q)) (2*π*p/q) = 0) :
    CyclicZero S f := by
  intro p q hq hp t ht he y
  have htau := periodPos.out
  have hp0 : 0 ≤ (p:ℝ) := by
    by_contra! hneg
    have hneg' : t < 0 := he ▸ div_neg_of_neg_of_pos
      (mul_neg_of_pos_of_neg htau hneg) (by positivity)
    exact (hi ht).1.not_gt hneg'
  have he' : 2*π*(p.natAbs:ℝ)/q = t := by
    rw [Nat.cast_natAbs, Int.cast_abs, abs_of_nonneg hp0]
    exact he.symm
  have hv := hz p.natAbs q hq hp (he'.symm ▸ ht) y
  rw [he'] at hv
  exact (mul_eq_zero.mp hv).resolve_left (one_div_ne_zero (by exact_mod_cast hq.ne'))

/-- Lemma 4.3 with the normalized cyclic and phase means of the paper.
The hypothesis is imposed only on reduced fractions in the step interval. -/
theorem lemma4_3 (hS : IsOpen S) (hi : S ⊆ Ioo 0 π)
    (hp : ∀ t ∈ S, Function.Periodic (fun y => f y t) (2*π))
    (ha : ∀ t ∈ S, ∀ y, AnalyticAt ℝ (Function.uncurry f) (y,t))
    (hz : ∀ p q : ℕ, 0 < q → Nat.Coprime p q → 2*π*p/q ∈ S → ∀ y : ℝ,
      (1 / (q:ℝ)) * ∑ j ∈ Finset.range q, f (y + j * (2*π*p/q)) (2*π*p/q) = 0) :
    ∃ v : ℝ → ℝ → ℝ, (∀ t ∈ S, Function.Periodic (fun y => v y t) (2*π)) ∧
      (∀ t ∈ S, ∀ y, AnalyticAt ℝ (Function.uncurry v) (y,t)) ∧
      (∀ t ∈ S, (1 / (2*π)) * (∫ y in (0:ℝ)..2*π, v y t) = 0) ∧
      ∀ t ∈ S, ∀ y, v (y+t) t - v y t = f y t := by
  obtain ⟨v,hv,hmean,he⟩ := division hS ⟨hp,ha⟩ (cyclicZero_of_mean hi hz)
  exact ⟨v,hv.periodic,hv.analytic,fun t ht => by rw [hmean t ht, mul_zero],he⟩

end PrimePeriod.Division
