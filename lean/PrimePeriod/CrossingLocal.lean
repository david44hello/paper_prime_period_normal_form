-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Mathlib
public import PrimePeriod.CrossingErrors

@[expose] public section

noncomputable section
open Filter Set MeasureTheory
open scoped Topology NNReal
namespace PrimePeriod.Crossing

/-- A symmetric multiplicative estimate is also meaningful at h=0. -/
def Rel (r x y : ℝ) : Prop := x ≤ r*y ∧ y ≤ r*x

variable {m h D M₀ h₀ D₀ r : ℝ}

theorem compare_q (hm : 0 < m) (hD : 0 < D) (hh : 0 ≤ h)
    (hm' : 0 < M₀) (hD' : 0 < D₀) (_hh' : 0 ≤ h₀) (hr : 1 ≤ r)
    (hx : m*h ≤ r*(M₀*h₀)) (hz : m*D ≤ r*(M₀*D₀)) :
    q m h D ≤ r * q M₀ h₀ D₀ := by
  have hr0 : 0 < r := by linarith
  have hb := pow_le_pow_left₀ (mul_nonneg hm.le hh) hx 2
  have ht := mul_le_mul_of_nonneg_right (show r ≤ r^2 by nlinarith)
    (mul_pos hm' hD').le
  have hq : q m h D ^ 2 ≤ (r * q M₀ h₀ D₀)^2 := by
    rw [q_sq hm hD, mul_pow r, q_sq hm' hD']
    nlinarith
  exact le_of_sq_le_sq hq (mul_pos hr0 (q_pos hm' hD' _)).le

theorem compare_peak (hm : 0 < m) (hD : 0 < D) (hh : 0 ≤ h)
    (hm' : 0 < M₀) (hD' : 0 < D₀) (hh' : 0 ≤ h₀) (hr : 1 ≤ r)
    (hx : M₀*h₀ ≤ r*(m*h)) (hz : m*D ≤ r*(M₀*D₀))
    (hq : q M₀ h₀ D₀ ≤ r * q m h D) :
    peak m h D ≤ r^2 * peak M₀ h₀ D₀ := by
  have hr0 : 0 < r := by linarith
  have hs : q M₀ h₀ D₀ + M₀*h₀ ≤ r*(q m h D + m*h) := by linarith
  have hq1 := q_pos hm hD h
  have hq2 := q_pos hm' hD' h₀
  rw [peak_rational hm hh hD, peak_rational hm' hh' hD', ← mul_div_assoc,
    div_le_div_iff₀ (by positivity) (by positivity)]
  have he := mul_le_mul hz hs (by positivity) (by positivity)
  linarith

theorem compare_logPeak (hm : 0 < m) (hD : 0 < D)
    (hm' : 0 < M₀) (hD' : 0 < D₀) (_hr : 1 ≤ r)
    (hg : peak m h D ≤ r^2 * peak M₀ h₀ D₀) (hq : q M₀ h₀ D₀ ≤ r * q m h D) :
    logPeak m h D ≤ r^5 * logPeak M₀ h₀ D₀ := by
  have hq1 := q_pos hm hD h
  have hq2 := q_pos hm' hD' h₀
  have he := mul_le_mul (pow_le_pow_left₀ (peak_pos hm hD _).le hg 2) hq hq2.le
    (sq_nonneg _)
  unfold logPeak
  rw [← mul_div_assoc, div_le_div_iff₀ (by positivity) (by positivity)]
  linarith

theorem perturbation {x y z χ : ℝ} (hr : 1 ≤ r) (hr' : r ≤ 2)
    (hxy : Rel (r^5) x y) (hy : 0 ≤ y) (hz : y ≤ z)
    (hχ : 0 ≤ χ) (hχ' : χ ≤ 1) (hχ'' : 1-χ ≤ r-1) :
    |χ*x-y| ≤ 32*(r-1)*z := by
  have hp : r^5 - 1 ≤ 31*(r-1) := by
    have hb : r^4+r^3+r^2+r+1 ≤ 31 := by
      have hh : 0 ≤ r := by linarith
      linarith [pow_le_pow_left₀ hh hr' 4, pow_le_pow_left₀ hh hr' 3, pow_le_pow_left₀ hh hr' 2]
    nlinarith [mul_le_mul_of_nonneg_left hb (sub_nonneg.mpr hr)]
  have hx : 0 ≤ x := by
    by_contra! h
    exact (mul_neg_of_pos_of_neg (pow_pos (show 0 < r by linarith) 5) h).not_ge
      (hy.trans hxy.2)
  have hdiff : |x-y| ≤ 31*(r-1)*y := by
    rw [abs_le]
    constructor
    · rcases le_total x y with h | h
      · nlinarith [hxy.2, mul_le_mul_of_nonneg_right hp hx,
          mul_le_mul_of_nonneg_left h (sub_nonneg.mpr hr)]
      · nlinarith [mul_nonneg (sub_nonneg.mpr hr) hy]
    · nlinarith [hxy.1, mul_le_mul_of_nonneg_right hp hy]
  apply (abs_sub_le _ (χ*y) _).trans
  rw [← mul_sub, abs_mul, abs_of_nonneg hχ, abs_sub_comm (χ*y), ← one_sub_mul,
    abs_mul, abs_of_nonneg (sub_nonneg.mpr hχ'), abs_of_nonneg hy]
  nlinarith [mul_le_of_le_one_left (abs_nonneg (x-y)) hχ',
    mul_le_mul_of_nonneg_right hχ'' hy, mul_le_mul_of_nonneg_left hz (sub_nonneg.mpr hr)]

theorem local_errors {χ : ℝ} (hm : 0 < m) (hD : 0 < D) (hh : 0 ≤ h)
    (hm' : 0 < M₀) (hD' : 0 < D₀) (hh' : 0 ≤ h₀) (hr : 1 ≤ r) (hr' : r ≤ 2)
    (hx : Rel r (m*h) (M₀*h₀)) (hz : Rel r (m*D) (M₀*D₀))
    (hχ : 0 ≤ χ) (hχ' : χ ≤ 1) (hχ'' : 1-χ ≤ r-1) :
    |χ*peak m h D-peak M₀ h₀ D₀| ≤ 32*(r-1)*peak M₀ h₀ D₀ ∧
    |χ*logPeak m h D-logPeak M₀ h₀ D₀| ≤ 32*(r-1)*peak M₀ h₀ D₀ := by
  have hq := compare_q hm hD hh hm' hD' hh' hr hx.1 hz.1
  have hq' := compare_q hm' hD' hh' hm hD hh hr hx.2 hz.2
  have hg := compare_peak hm hD hh hm' hD' hh' hr hx.2 hz.1 hq'
  have hg' := compare_peak hm' hD' hh' hm hD hh hr hx.1 hz.2 hq
  have hle : r^2 ≤ r^5 := pow_le_pow_right₀ hr (by norm_num)
  have hp := peak_pos hm' hD' h₀
  have hb := logPeak_bounds hm' hh' hD'
  exact ⟨perturbation hr hr' ⟨hg.trans (mul_le_mul_of_nonneg_right hle hp.le),
    hg'.trans (mul_le_mul_of_nonneg_right hle (peak_pos hm hD _).le)⟩ hp.le le_rfl hχ hχ' hχ'',
    perturbation hr hr' ⟨compare_logPeak hm hD hm' hD' hr hg hq',
      compare_logPeak hm' hD' hm hD hr hg' hq⟩ hb.1 hb.2 hχ hχ' hχ''⟩


theorem Rel.scale {x y z : ℝ} (h : Rel r x y) (hz : 0 ≤ z) :
    Rel r (z*x) (z*y) := by
  constructor
  · linarith [mul_le_mul_of_nonneg_left h.1 hz]
  · linarith [mul_le_mul_of_nonneg_left h.2 hz]

theorem Rel.mono {x y t : ℝ} (h : Rel r x y) (hx : 0 ≤ x) (hy : 0 ≤ y)
    (ht : r ≤ t) : Rel t x y :=
  ⟨h.1.trans (mul_le_mul_of_nonneg_right ht hy), h.2.trans (mul_le_mul_of_nonneg_right ht hx)⟩

theorem Rel.of_pos {x y : ℝ} (h : Rel r x y) (hr : 0 < r) (hy : 0 < y) : 0 < x :=
  pos_of_mul_pos_right (hy.trans_le h.2) hr.le

theorem relative_germ {f : ℝ → ℝ} {a : ℝ} (hf : DifferentiableAt ℝ f a) (ha : 0 < f a) :
    ∃ K : ℝ, 0 < K ∧ ∀ᶠ x in 𝓝 a, Rel (1+K*|x-a|) (f x) (f a) := by
  obtain ⟨C,hC,hb⟩ := Asymptotics.isBigO_iff'.mp hf.isBigO_sub
  refine ⟨2*C/f a, by positivity, ?_⟩
  filter_upwards [hb, hf.continuousAt.eventually (lt_mem_nhds (show f a/2 < f a by linarith))]
    with x hx hx'
  simp only [Real.norm_eq_abs, abs_le] at hx
  have ht : f a/2 < f x := hx'
  constructor
  · field_simp
    nlinarith [mul_nonneg hC.le (abs_nonneg (x-a))]
  · field_simp
    nlinarith [mul_le_mul_of_nonneg_left hx.1 ha.le,
      mul_le_mul_of_nonneg_left ht.le (mul_nonneg hC.le (abs_nonneg (x-a)))]

variable {μ T a : ℝ} {H₁ D₁ : ℝ → ℝ} {N d : ℕ}

theorem offset_relative (ho : Offset T H₁ D₁) (hz : H₁ a = 0) (hd : 0 < D₁ a) (μ : ℝ) :
    ∃ K : ℝ, 0 < K ∧ ∀ᶠ x in 𝓝 a,
      Rel (1+K*|x-a|) (Real.exp (μ*(x-a))*D₁ x) (D₁ a) := by
  have step : ∀ s : Set ℝ, a ∈ s → ∀ f, AnalyticAt ℝ f a → D₁ =ᶠ[𝓝[s] a] f →
      ∃ K : ℝ, 0 < K ∧ ∀ᶠ x in 𝓝[s] a,
        Rel (1+K*|x-a|) (Real.exp (μ*(x-a))*D₁ x) (D₁ a) := by
    intro s hs f hf he
    have he' : Real.exp (μ*(a-a))*f a = D₁ a := by
      simp [← he.eq_of_nhdsWithin hs]
    have hdiff : DifferentiableAt ℝ (fun x => Real.exp (μ*(x-a))*f x) a :=
      DifferentiableAt.mul (by fun_prop) hf.differentiableAt
    obtain ⟨K,hK,hb⟩ := relative_germ hdiff (by rwa [he'])
    refine ⟨K,hK,?_⟩
    filter_upwards [he, hb.filter_mono nhdsWithin_le_nhds] with x hx hx'
    rw [hx]
    simpa only [he'] using hx'
  obtain ⟨f,hf,he⟩ := ho.left a hz
  obtain ⟨g,hg,he'⟩ := ho.right a hz
  obtain ⟨K,hK,hb⟩ := step (Iic a) le_rfl f hf he
  obtain ⟨L,hL,hb'⟩ := step (Ici a) le_rfl g hg he'
  refine ⟨K+L, by positivity, ?_⟩
  rw [← nhdsLE_sup_nhdsGE, eventually_sup]
  constructor
  · filter_upwards [hb] with x hx
    exact hx.mono (hx.of_pos (by positivity) hd).le hd.le (by nlinarith [abs_nonneg (x-a)])
  · filter_upwards [hb'] with x hx
    exact hx.mono (hx.of_pos (by positivity) hd).le hd.le (by nlinarith [abs_nonneg (x-a)])

theorem root_relative (hp : Profile μ T H₁ N) (hi : AtIndex H₁ a d) :
    ∃ A K : ℝ, 0 < A ∧ 0 < K ∧
      Tendsto (fun x => Real.sqrt (H₁ x) / |x-a|^d) (𝓝[≠] a) (𝓝 A) ∧
      ∀ᶠ x in 𝓝 a, Rel (1+K*|x-a|) (Real.exp (μ*(x-a))*Real.sqrt (H₁ x)) (A*|x-a|^d) := by
  obtain ⟨f,hf,hne,he⟩ := (hp.analytic a).analyticOrderAt_eq_natCast.mp hi.2
  have hpos : 0 < f a := by
    apply lt_of_le_of_ne _ hne.symm
    apply ge_of_tendsto (hf.continuousAt.tendsto.mono_left (nhdsWithin_le_nhds (s := {a}ᶜ)))
    filter_upwards [he.filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin] with x hx hxa
    have hxa' : x-a ≠ 0 := sub_ne_zero.mpr hxa
    have hn := hp.nonneg x
    rw [hx, smul_eq_mul, pow_mul] at hn
    exact nonneg_of_mul_nonneg_right hn (pow_pos (sq_pos_of_ne_zero hxa') _)
  have he' : ∀ᶠ x in 𝓝 a, Real.sqrt (H₁ x) = |x-a|^d * Real.sqrt (f x) := by
    filter_upwards [he] with x hx
    rw [hx, smul_eq_mul, Nat.mul_comm 2 d, pow_mul, Real.sqrt_mul (by positivity),
      Real.sqrt_sq_eq_abs, abs_pow]
  have hdiff : DifferentiableAt ℝ (fun x => Real.exp (μ*(x-a))*Real.sqrt (f x)) a :=
    DifferentiableAt.mul (by fun_prop) (hf.differentiableAt.sqrt hne)
  obtain ⟨K,hK,hb⟩ := relative_germ hdiff (by simp [hpos])
  refine ⟨Real.sqrt (f a), K, by positivity, hK, ?_, ?_⟩
  · apply (hf.continuousAt.sqrt.tendsto.mono_left nhdsWithin_le_nhds).congr'
    filter_upwards [he'.filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin] with x hx hxa
    have hxa' : x-a ≠ 0 := sub_ne_zero.mpr hxa
    rw [hx, mul_div_cancel_left₀ _ (by positivity)]
  · filter_upwards [hb,he'] with x hx hx'
    rw [hx']
    simpa [mul_comm, mul_left_comm, mul_assoc] using hx.scale (show 0 ≤ |x-a|^d by positivity)

end PrimePeriod.Crossing
end
