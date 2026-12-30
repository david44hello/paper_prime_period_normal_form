-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Mathlib
public import PrimePeriod.Flux

@[expose] public section

noncomputable section
open Filter Set MeasureTheory Real
open scoped Topology
namespace PrimePeriod.Crossing

/-! # Strict contributions in (pastsum)

For a match at a, the latest copies have centers a - lag T a b. Their
intervals fit in the last period even when the endpoint y moves slightly.
The sum of their leading coefficients is past(a) times the geometric
factor 1 - exp(-μ * beta n * T). The identity `PastCopies.shift` therefore
allows induction on the number of remaining periods. The error contracts
by exp(-μ * loss n * T), and one extra strict interval supplies the
lower-order positive term in `PastEstimate`.
-/

/-- Strict part of the logarithmic derivative on the characteristic through (y,m). -/
def strictDensity (μ c : ℝ) (H D : ℝ → ℝ) (y m s : ℝ) :=
  μ * cutoff c (D s) * logPeak (m * exp (μ*(s-y))) (sqrt (H s)) (max (D s) c)

/-- Only the part of the characteristic above log-amplitude 2 is needed. -/
def strictPast (μ c : ℝ) (H D : ℝ → ℝ) (y m : ℝ) :=
  ∫ s in y - (log m - 2) / μ..y, strictDensity μ c H D y m s

namespace PastCopies

variable {μ T c a b m y z δ K : ℝ} {H D : ℝ → ℝ} {N n d i : ℕ}

theorem cont (hp : Profile μ T H N) (ho : Offset T H D) (hc : 0 < c)
    (y : ℝ) (hm : 0 < m) : Continuous (strictDensity μ c H D y m) := by
  have hH : Continuous H := continuous_iff_continuousAt.mpr fun x => (hp.analytic x).continuousAt
  have hD := ho.continuous
  have hq : Continuous (fun s => q (m * exp (μ*(s-y))) (sqrt (H s)) (max (D s) c)) := by
    unfold q
    fun_prop
  have hl : Continuous (fun s => logPeak (m * exp (μ*(s-y))) (sqrt (H s)) (max (D s) c)) := by
    unfold logPeak peak
    refine Continuous.div (by fun_prop) (continuous_const.mul hq) ?_
    exact fun s => mul_ne_zero (by norm_num)
      (q_pos (mul_pos hm (exp_pos _)) (hc.trans_le (le_max_right _ _)) _).ne'
  exact Continuous.mul (by unfold cutoff; fun_prop) hl

theorem nn (hμ : 0 < μ) (hc : 0 < c) (hm : 0 < m) (H D : ℝ → ℝ) (y s : ℝ) :
    0 ≤ strictDensity μ c H D y m s :=
  mul_nonneg (mul_nonneg hμ.le (cutoff_bounds _ _).1)
    (logPeak_bounds (mul_pos hm (exp_pos _)) (sqrt_nonneg _)
      (hc.trans_le (le_max_right _ _))).1

theorem nonneg (hμ : 0 < μ) (hc : 0 < c) (hm : exp 2 ≤ m) (H D : ℝ → ℝ) (y : ℝ) :
    0 ≤ strictPast μ c H D y m := by
  have hm' := (exp_pos _).trans_le hm
  have hl : 2 ≤ log m := (le_log_iff_exp_le hm').mpr hm
  exact intervalIntegral.integral_nonneg (sub_le_self _ (div_nonneg (sub_nonneg.mpr hl) hμ.le))
    fun s _ => nn hμ hc hm' H D y s

/-- Remove one complete period. The starting point of the truncated integral
moves by exactly one period when the final amplitude decreases. -/
theorem shift (hp : Profile μ T H N) (ho : Offset T H D) (hc : 0 < c)
    (y : ℝ) (hm : 0 < m) :
    strictPast μ c H D y m =
      strictPast μ c H D y (m * exp (-(μ*T))) +
      ∫ s in y-T..y, strictDensity μ c H D y m s := by
  have hμ := hp.mu_pos
  have hi := cont hp ho hc y hm
  unfold strictPast
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (hi.intervalIntegrable _ (y-T)) (hi.intervalIntegrable _ y)]
  congr 1
  have hs := intervalIntegral.integral_comp_add_right (strictDensity μ c H D y (m * exp (-(μ*T))))
      (a := y - (log m - 2) / μ) (b := y-T) T
  rw [sub_add_cancel, show y - (log m - 2) / μ + T = y - (log (m * exp (-(μ*T))) - 2) / μ by
    rw [log_mul hm.ne' (exp_pos _).ne', log_exp]; field_simp; ring] at hs
  rw [← hs]
  apply intervalIntegral.integral_congr
  intro s _
  simp only [strictDensity, ho.periodic s, hp.periodic s, mul_assoc, ← exp_add]
  rw [show -(μ*T) + μ*(s+T-y) = μ*(s-y) by ring]

def lag (T a b : ℝ) := T * Int.fract ((a-b)/T)
def center (T a b : ℝ) := a - lag T a b

theorem lag_mem (hT : 0 < T) (a b : ℝ) : lag T a b ∈ Ico (0:ℝ) T :=
  ⟨mul_nonneg hT.le (Int.fract_nonneg _),
    mul_lt_of_lt_one_right hT (Int.fract_lt_one _)⟩

theorem center_eq (hT : 0 < T) (a b : ℝ) :
    ∃ k : ℤ, center T a b = b + k • T := by
  refine ⟨⌊(a-b)/T⌋, ?_⟩
  unfold center lag Int.fract
  rw [zsmul_eq_mul]
  field_simp
  ring

theorem isolated (hp : Profile μ T H N) (hb : H b = 0) :
    ∃ ε > (0:ℝ), ∀ x, |x-b| < ε → H x = 0 → x = b := by
  rcases (hp.analytic b).eventually_eq_zero_or_eventually_ne_zero with h | h
  · have ht : analyticOrderAt H b = ⊤ := analyticOrderAt_eq_top.mpr h
    have := hp.maximal _ hb
    rw [ht] at this
    exact (ENat.natCast_ne_top (2*N) (top_le_iff.mp this)).elim
  · rw [eventually_nhdsWithin_iff] at h
    obtain ⟨ε,hε,he⟩ := Metric.eventually_nhds_iff.mp h
    refine ⟨ε,hε, fun x hx hx0 => by_contra fun hne => ?_⟩
    exact he (show dist x b < ε by rwa [Real.dist_eq]) hne hx0

theorem zeros_finite (hp : Profile μ T H N) :
    {b | b ∈ Ico (0:ℝ) T ∧ H b = 0}.Finite := by
  have hH : Continuous H := continuous_iff_continuousAt.mpr fun x => (hp.analytic x).continuousAt
  have hC : IsCompact (Icc (0:ℝ) T ∩ {b | H b = 0}) :=
    isCompact_Icc.inter_right (isClosed_eq hH continuous_const)
  apply Set.Finite.subset (hC.finite _)
  · exact fun b hb => ⟨Ico_subset_Icc_self hb.1,hb.2⟩
  rw [isDiscrete_iff_forall_mem_exists_isOpen]
  intro b hb
  obtain ⟨ε,hε,he⟩ := isolated hp hb.2
  refine ⟨Metric.ball b ε, Metric.isOpen_ball, Set.eq_singleton_iff_unique_mem.mpr
    ⟨⟨Metric.mem_ball_self hε,hb⟩,?_⟩⟩
  exact fun x hx => he x (by simpa only [Metric.mem_ball,Real.dist_eq] using hx.1) hx.2.2

theorem representative (hp : Profile μ T H N) (ho : Offset T H D) (hs : Strict H D d) :
    ∃ b ∈ Ico (0:ℝ) T, AtIndex H b d ∧ 0 < D b := by
  obtain ⟨z,hz,hD⟩ := hs
  obtain ⟨k,hk⟩ := center_eq hp.period_pos z 0
  let b := lag T z 0
  have he : b + k • T = z := by unfold center at hk; dsimp [b]; linarith
  refine ⟨b, lag_mem hp.period_pos z 0,
    ⟨by rw [← hp.periodic.zsmul k b, he]; exact hz.1, ?_⟩,
    by rw [← ho.periodic.zsmul k b, he]; exact hD⟩
  obtain ⟨f,hf,hf0,hf'⟩ := (hp.analytic z).analyticOrderAt_eq_natCast.mp hz.2
  have ha : AnalyticAt ℝ (fun x => x + k • T) b :=
    analyticAt_id.add analyticAt_const
  have ht : Tendsto (fun x => x + k • T) (𝓝 b) (𝓝 z) := he ▸ ha.continuousAt.tendsto
  apply (hp.analytic b).analyticOrderAt_eq_natCast.mpr
  have hf'': AnalyticAt ℝ f ((fun x => x + k • T) b) := by dsimp; rwa [he]
  refine ⟨fun x => f (x + k • T), hf''.comp (f := fun x => x + k • T) ha,
    by dsimp; rwa [he], ?_⟩
  filter_upwards [ht.eventually hf'] with x hx
  change H (x + k • T) = (x + k • T - z)^(2*d) • f (x + k • T) at hx
  rwa [hp.periodic.zsmul k x, show x + k • T - z = x-b by linarith] at hx

theorem center_inj (hT : 0 < T) (ha : a ∈ Ico (0:ℝ) T) (hb : b ∈ Ico (0:ℝ) T)
    (x : ℝ) (h : center T x a = center T x b) : a = b := by
  have hres (z : ℝ) (hz : z ∈ Ico (0:ℝ) T) : T * Int.fract (center T x z / T) = z := by
    obtain ⟨k,hk⟩ := center_eq hT x z
    rw [hk,zsmul_eq_mul,add_div,mul_div_cancel_right₀ _ hT.ne',Int.fract_add_intCast,
      Int.fract_eq_self.mpr ⟨div_nonneg hz.1 hT.le,(div_lt_one hT).mpr hz.2⟩]
    field_simp
  exact (hres a ha).symm.trans (by rw [h]; exact hres b hb)

/-- Radius conditions include spare space on both sides for moving the endpoint. -/
structure Good (T c : ℝ) (H D : ℝ → ℝ) (b δ : ℝ) : Prop where
  pos : 0 < δ
  small : 2*δ ≤ T
  zero : H b = 0
  full : ∀ x, |x-b| ≤ 2*δ → 2*c < D x
  unique : ∀ x, |x-b| ≤ 2*δ → H x = 0 → x = b

theorem good_radius (hp : Profile μ T H N) (ho : Offset T H D)
    (hb : H b = 0) (hD : 2*c < D b) {ρ : ℝ} (hρ : 0 < ρ) :
    ∃ δ ≤ ρ, Good T c H D b δ := by
  obtain ⟨r,hr,hiso⟩ := isolated hp hb
  obtain ⟨t,ht,ht'⟩ := Metric.eventually_nhds_iff.mp
    (ho.continuous.continuousAt.eventually (lt_mem_nhds hD))
  have hT := hp.period_pos
  let δ := min ρ (min (T/2) (min (t/4) (r/4)))
  have he : δ ≤ ρ ∧ δ ≤ T/2 ∧ δ ≤ t/4 ∧ δ ≤ r/4 := by
    simp only [← le_min_iff]; exact le_rfl
  refine ⟨δ,he.1,by unfold δ; positivity,by linarith [he.2.1],hb,?_,?_⟩
  · intro x hx
    exact ht' (show dist x b < t by rw [Real.dist_eq]; linarith [he.2.2.1])
  · intro x hx
    exact hiso x (by linarith [he.2.2.2])

theorem Good.translate (hg : Good T c H D b δ) (hp : Profile μ T H N)
    (ho : Offset T H D) (hz : ∃ k : ℤ, z = b + k • T) : Good T c H D z δ := by
  obtain ⟨k,rfl⟩ := hz
  refine ⟨hg.pos,hg.small,by rw [hp.periodic.zsmul k b]; exact hg.zero,?_,?_⟩
  · intro x hx
    rw [← ho.periodic.sub_zsmul_eq k]
    exact hg.full _ (by rwa [sub_right_comm,← sub_add_eq_sub_sub])
  · intro x hx hx0
    have he := hg.unique (x - k • T) (by rwa [sub_right_comm,← sub_add_eq_sub_sub])
      (by rwa [hp.periodic.sub_zsmul_eq])
    linarith

theorem Good.fits (hg : Good T c H D b δ) (hp : Profile μ T H N)
    (ho : Offset T H D) (hc : 0 < c) (ha : D a = 0) (hy : |y-a| ≤ δ) :
    y-T ≤ center T a b - δ ∧ center T a b + δ ≤ y := by
  have h := hg.translate hp ho (center_eq hp.period_pos a b)
  have hl := lag_mem hp.period_pos a b
  have hsep (x : ℝ) (hx : D x = 0) : 2*δ < |x-center T a b| := by
    by_contra! hle
    have := h.full x hle
    linarith
  have h₁ := hsep a ha
  have h₂ := hsep (a-T) (by rwa [ho.periodic.sub_eq])
  unfold center at h₁ h₂ ⊢
  rw [abs_of_nonneg (by linarith [hl.1])] at h₁
  rw [abs_of_nonpos (by linarith [hl.2])] at h₂
  constructor <;> linarith [(abs_le.mp hy).1, (abs_le.mp hy).2]

/-- Complete copies at distinct representatives have disjoint interiors,
since the larger of the two doubled windows would otherwise contain both zeros. -/
theorem sum_copies (hp : Profile μ T H N) (ho : Offset T H D)
    (hc : 0 < c) (hm : 0 < m) (y a : ℝ) (S : Finset ℝ) (r : ℝ → ℝ)
    (hs : ∀ b ∈ S, b ∈ Ico (0:ℝ) T ∧ Good T c H D b (r b) ∧
      y-T ≤ center T a b - r b ∧ center T a b + r b ≤ y) :
    (∑ b ∈ S, ∫ s in center T a b - r b..center T a b + r b,
        strictDensity μ c H D y m s) ≤
      ∫ s in y-T..y, strictDensity μ c H D y m s := by
  let I := fun b => Ioc (center T a b - r b) (center T a b + r b)
  have hT := hp.period_pos
  have hgood (b) (hb : b ∈ S) := (hs b hb).2.1.translate hp ho (center_eq hT a b)
  have hdis : (↑S : Set ℝ).PairwiseDisjoint I := by
    rw [Set.pairwiseDisjoint_iff]
    rintro b hb d hd ⟨x,⟨h₁,h₂⟩,⟨h₃,h₄⟩⟩
    have h := hgood b hb
    have h' := hgood d hd
    apply center_inj hT (hs b hb).1 (hs d hd).1 a
    rcases le_total (r b) (r d) with hle | hle
    · exact h'.unique _ (abs_le.mpr (by constructor <;> linarith)) h.zero
    · exact (h.unique _ (abs_le.mpr (by constructor <;> linarith)) h'.zero).symm
  have hsub : (⋃ b ∈ S, I b) ⊆ Ioc (y-T) y := by
    refine iUnion₂_subset fun b hb => ?_
    exact Ioc_subset_Ioc (hs b hb).2.2.1 (hs b hb).2.2.2
  have hi := cont hp ho hc y hm
  rw [intervalIntegral.integral_of_le (by linarith : y-T ≤ y)]
  refine le_trans ?_ (setIntegral_mono_set (hi.integrableOn_Icc.mono_set Ioc_subset_Icc_self)
    (ae_of_all _ (nn hp.mu_pos hc hm H D y)) (ae_of_all volume fun x => @hsub x))
  rw [integral_biUnion_finset S (s := I) (fun _ _ => measurableSet_Ioc) hdis
    (fun _ _ => hi.integrableOn_Icc.mono_set Ioc_subset_Icc_self)]
  apply le_of_eq
  refine Finset.sum_congr rfl fun b hb => intervalIntegral.integral_of_le ?_
  linarith [(hgood b hb).pos]

def copyCost (μ c : ℝ) (H D : ℝ → ℝ) (y m z δ : ℝ) :=
  ∫ s in z-δ..z+δ, strictDensity μ c H D y m s

theorem copy_eq (hp : Profile μ T H N) (ho : Offset T H D) (hc : 0 < c)
    (hg : Good T c H D b δ) (hz : ∃ k : ℤ, z = b + k • T) (y m : ℝ) :
    copyCost μ c H D y m z δ =
      μ * ∫ s in -δ..δ, localPeak logPeak μ b H D (fun _ => 1) (m * exp (μ*(z-y))) s := by
  unfold copyCost
  rw [sub_eq_add_neg, ← intervalIntegral.integral_comp_add_left,
    ← intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_congr
  intro s hs
  rw [uIcc_of_le (by linarith [hg.pos])] at hs
  have hD := hg.full (b+s) (by
    rw [add_sub_cancel_left]
    exact (abs_le.mpr hs).trans (by linarith [hg.pos]))
  obtain ⟨k,hk⟩ := hz
  have hx : z+s = b+s+k • T := by rw [hk]; abel
  simp only [strictDensity,localPeak,hx,hp.periodic.zsmul k (b+s),ho.periodic.zsmul k (b+s),
    cutoff_full hc hD.le,max_eq_left (show c ≤ D (b+s) by linarith),mul_one,one_mul]
  rw [mul_assoc m, ← exp_add, ← hx, show μ*(z-y)+μ*s = μ*(z+s-y) by ring]

def weight (μ : ℝ) (H D : ℝ → ℝ) (b : ℝ) (d : ℕ) :=
  μ * (beta d * coeff d (rootCoeff H b d) (D b))

def err (d : ℕ) (m : ℝ) := m ^ loss d * log m

theorem loss_pos (hd : 3 ≤ d) : 0 < loss d := by
  have h : 3 ≤ (d:ℝ) := by exact_mod_cast hd
  have h' : 0 < (d:ℝ) := by linarith
  unfold loss beta
  field_simp
  linarith

theorem pow_exp (hm : 0 < m) (u b : ℝ) : (m * exp u)^b = m^b * exp (u*b) := by
  rw [mul_rpow hm.le (exp_pos _).le, exp_mul]

theorem loss_nonneg (hd : 2 ≤ d) : 0 ≤ loss d := by
  rcases hd.eq_or_lt with h | h
  · subst d
    norm_num [loss,beta]
  · exact (loss_pos h).le

theorem err_mono (hd : 2 ≤ d) {R : ℝ} (hR : 1 ≤ R) (hRm : R ≤ m) (hm : 2 ≤ m) :
    R ^ loss d * log (2*R) ≤ 2 * err d m := by
  have hR0 : 0 < R := by linarith
  have hm0 : 0 < m := by linarith
  have hlog := log_le_log (show 0 < 2*R by positivity)
    (mul_le_mul (show (2:ℝ) ≤ m from hm) hRm hR0.le hm0.le)
  rw [log_mul hm0.ne' hm0.ne'] at hlog
  calc
    _ ≤ m ^ loss d * (log m + log m) :=
      mul_le_mul (rpow_le_rpow hR0.le hRm (loss_nonneg hd)) hlog
        (log_nonneg (by linarith)) (by positivity)
    _ = _ := by unfold err; ring

/-- The estimate holds simultaneously for every translated complete window
whose center is within the two preceding periods. -/
theorem complete_copy (hp : Profile μ T H N) (ho : Offset T H D) (hc : 0 < c)
    (hb : AtIndex H b d) (hD : 2*c < D b) (hd : 2 ≤ d) :
    ∃ δ C p : ℝ, Good T c H D b δ ∧ 0 < C ∧ 0 < p ∧ 0 < weight μ H D b d ∧
      ∀ᶠ m : ℝ in atTop, ∀ y z : ℝ, (∃ k : ℤ, z = b + k • T) →
        y - 2*T ≤ z → z ≤ y →
        |copyCost μ c H D y m z δ -
          weight μ H D b d * (m * exp (μ*(z-y))) ^ beta d| ≤ C * err d m ∧
        p * m ^ beta d ≤ copyCost μ c H D y m z δ := by
  have hμ := hp.mu_pos
  have hT := hp.period_pos
  have hβ := beta_pos (show 1 < d by omega)
  obtain ⟨A,ρ,_,hρ,hcoef,hl,hest⟩ := peakcost hp ho hb (by linarith) (by omega)
  obtain ⟨δ,hδ,hg⟩ := good_radius hp ho hb.1 hD hρ
  obtain ⟨B,hB,hO⟩ := (hest δ hg.pos hδ (fun _ => 1) measurable_const
    (fun _ => ⟨zero_le_one,le_rfl⟩) (Eventually.of_forall fun _ => rfl)).2.exists_pos
  have hw : 0 < weight μ H D b d := by
    unfold weight
    rw [rootCoeff_eq hl]
    positivity
  let q₀ := exp (μ*(-2*T))
  let p := weight μ H D b d * q₀ ^ beta d / 2
  let C := μ * B * 2
  have hq : 0 < q₀ := exp_pos _
  have hC : 0 < C := by unfold C; positivity
  have hpos : 0 < p := by unfold p; positivity
  have hsmall : loss d < beta d := by
    have : 0 < (d:ℝ) := by exact_mod_cast (show 0 < d by omega)
    exact sub_lt_self _ (by positivity)
  refine ⟨δ,C,p,hg,hC,hpos,hw,?_⟩
  obtain ⟨M,hM⟩ := eventually_atTop.1 (hO.bound.and (eventually_ge_atTop 1))
  filter_upwards [eventually_ge_atTop 2,
    (tendsto_id.atTop_mul_const hq).eventually (eventually_ge_atTop M),
    log_absorbed hβ hsmall hpos hC 0] with m hm hm' hsmall'
  intro y z hz hz₁ hz₂
  have hm0 : 0 < m := by linarith
  let R := m * exp (μ*(z-y))
  have hR : m * q₀ ≤ R := by
    apply mul_le_mul_of_nonneg_left _ hm0.le
    exact exp_le_exp.mpr (mul_le_mul_of_nonneg_left (by linarith) hμ.le)
  have hr : R ≤ m := mul_le_of_le_one_right hm0.le
    (exp_le_one_iff.mpr (mul_nonpos_of_nonneg_of_nonpos hμ.le (by linarith)))
  obtain ⟨he,hR1⟩ := hM R (le_trans hm' hR)
  have hbound : |copyCost μ c H D y m z δ - weight μ H D b d * R ^ beta d| ≤
      C * err d m := by
    rw [copy_eq hp ho hc hg hz]
    unfold weight C
    rw [rootCoeff_eq hl,mul_assoc μ (beta d * coeff d A (D b)),← mul_sub,abs_mul,abs_of_pos hμ]
    simp only [Real.norm_eq_abs] at he
    rw [abs_of_nonneg (mul_nonneg (rpow_nonneg (by linarith : 0 ≤ R) _)
      (log_nonneg (by linarith : 1 ≤ 2*R)))] at he
    have habs := he.trans (mul_le_mul_of_nonneg_left (err_mono hd hR1 hr hm) hB.le)
    dsimp [R] at habs ⊢
    linarith only [mul_le_mul_of_nonneg_left habs hμ.le]
  refine ⟨hbound, ?_⟩
  have hmain := mul_le_mul_of_nonneg_left (rpow_le_rpow (by positivity) hR hβ.le) hw.le
  rw [mul_rpow hm0.le hq.le] at hmain
  change 0 + C * err d m ≤ p * m ^ beta d at hsmall'
  unfold p at hsmall' ⊢
  linarith only [hmain,hsmall',(abs_le.mp hbound).1]

/-- Place a full copy in the preceding two periods, even when y itself
is in a strict interval. -/
theorem uniform (hp : Profile μ T H N) (ho : Offset T H D) (hc : 0 < c)
    (hcut : ∀ b, H b = 0 → 0 < D b → 2*c < D b)
    (hs : Strict H D n) (hn : 2 ≤ n) :
    ∃ p > (0:ℝ), ∀ᶠ m in atTop, ∀ y, p * m ^ beta n ≤ strictPast μ c H D y m := by
  obtain ⟨b,hb,hD⟩ := hs
  obtain ⟨δ,_,p,hg,_,hpos,_,he⟩ := complete_copy hp ho hc hb (hcut b hb.1 hD) hn
  have hμ := hp.mu_pos
  have hT := hp.period_pos
  refine ⟨p,hpos,?_⟩
  filter_upwards [he, eventually_gt_atTop (0:ℝ),
    tendsto_log_atTop.eventually (eventually_ge_atTop (2+2*T*μ))] with m hcopy hm hl
  intro y
  let z := center T (y-T/2) b
  have h₁ : y-2*T ≤ z-δ ∧ z+δ ≤ y := by
    have hx := lag_mem hT (y-T/2) b
    dsimp [z,center]
    constructor <;> linarith [hx.1,hx.2,hg.small]
  have ht : 2*T ≤ (log m - 2)/μ := (le_div_iff₀ hμ).mpr (by linarith)
  refine (hcopy y z (center_eq hT _ _) (by linarith [hg.pos,h₁.1])
    (by linarith [hg.pos,h₁.2])).2.trans ?_
  exact intervalIntegral.integral_mono_interval (by linarith [h₁.1]) (by linarith [hg.pos])
    h₁.2 (ae_of_all _ (nn hμ hc hm H D y)) ((cont hp ho hc y hm).intervalIntegrable _ _)

def mass (μ T : ℝ) (H D : ℝ → ℝ) (n : ℕ) (a b : ℝ) :=
  weight μ H D b n * exp (-(μ*beta n*lag T a b))

theorem mlarge (hn : 0 < n) (K : ℝ) (hδ : 0 < δ) :
    ∀ᶠ m : ℝ in atTop, K * m ^ (-(1/(n:ℝ))) ≤ δ := by
  have hn' : 0 < (n:ℝ) := by exact_mod_cast hn
  have ht := (tendsto_rpow_neg_atTop (show 0 < 1/(n:ℝ) by positivity)).const_mul K
  rw [mul_zero] at ht
  exact ht.eventually (ge_mem_nhds hδ)

/-- Replacing y by a in the leading term costs at most order m^(beta n - 1/n).
Only a lower bound on the exponential is needed. -/
theorem replace_endpoint (hp : Profile μ T H N) (hn : 4 ≤ n) (hK : 0 < K)
    (hw : 0 < weight μ H D b n) (hm : 1 ≤ m) (hl : 1 ≤ log m)
    (hy : |y-a| ≤ K * m ^ (-(1/(n:ℝ)))) :
    mass μ T H D n a b * m ^ beta n -
      weight μ H D b n * (μ*beta n) * K * err n m ≤
    weight μ H D b n * (m * exp (μ*(center T a b-y))) ^ beta n := by
  have hm0 : 0 < m := by linarith
  have hμ := hp.mu_pos
  have hβ := beta_pos (show 1 < n by omega)
  have hb : 0 < μ*beta n := mul_pos hμ hβ
  have he : exp (-(μ*beta n*lag T a b)) ≤ 1 :=
    exp_le_one_iff.mpr (neg_nonpos.mpr
      (mul_nonneg hb.le (lag_mem hp.period_pos _ _).1))
  have hmw : mass μ T H D n a b ≤ weight μ H D b n :=
    mul_le_of_le_one_right hw.le he
  have hmpos : 0 ≤ mass μ T H D n a b := mul_nonneg hw.le (exp_pos _).le
  have hne : 1 - μ*beta n*(K*m^(-(1/(n:ℝ)))) ≤ exp (μ*beta n*(a-y)) := by
    apply le_trans _ (add_one_le_exp _)
    linarith only [mul_le_mul_of_nonneg_left (le_trans (le_abs_self (y-a)) hy) hb.le]
  have hpow : m ^ beta n * m ^ (-(1/(n:ℝ))) ≤ err n m := by
    rw [← rpow_add hm0, ← sub_eq_add_neg]
    have h := (strict_exponents (i := n) hn (by omega)).2.2.1
    exact (rpow_le_rpow_of_exponent_le hm h).trans
      (le_mul_of_one_le_right (by positivity) hl)
  have herror := mul_le_mul
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hmw hb.le) hK.le) hpow
    (by positivity) (by positivity)
  rw [pow_exp hm0, show μ*(center T a b-y)*beta n =
    -(μ*beta n*lag T a b) + μ*beta n*(a-y) by unfold center; ring, exp_add]
  have hprod := mul_le_mul_of_nonneg_left hne
    (mul_nonneg hmpos (rpow_pos_of_pos hm0 (beta n)).le)
  unfold mass at hprod herror ⊢
  linarith only [hprod,herror]

theorem top_copy (hp : Profile μ T H N) (ho : Offset T H D) (hc : 0 < c)
    (hb : AtIndex H b n) (hD : 2*c < D b) (hn : 4 ≤ n) (hK : 0 < K) :
    ∃ δ L : ℝ, Good T c H D b δ ∧ 0 < L ∧
      ∀ᶠ m : ℝ in atTop, ∀ y a : ℝ, D a = 0 → |y-a| ≤ K*m^(-(1/(n:ℝ))) →
      (y-T ≤ center T a b - δ ∧ center T a b + δ ≤ y) ∧
      mass μ T H D n a b * m ^ beta n - L * err n m ≤
        copyCost μ c H D y m (center T a b) δ := by
  obtain ⟨δ,C,_,hg,hC,_,hw,he⟩ := complete_copy hp ho hc hb hD (by omega)
  have hβ := beta_pos (show 1 < n by omega)
  have hμ := hp.mu_pos
  have hT := hp.period_pos
  refine ⟨δ,C + weight μ H D b n * (μ*beta n) * K,hg,by positivity,?_⟩
  filter_upwards [he, mlarge (show 0 < n by omega) K hg.pos,
    eventually_ge_atTop 1, tendsto_log_atTop.eventually (eventually_ge_atTop 1)]
    with m hcopy hδ hm hl
  intro y a ha hy
  have h := hg.fits hp ho hc ha (hy.trans hδ)
  have he' := (hcopy y _ (center_eq hT a b) (by linarith [h.1,hg.pos])
    (by linarith [h.2,hg.pos])).1
  refine ⟨h,?_⟩
  linarith only [(abs_le.mp he').1,replace_endpoint hp hn hK hw hm hl hy]

def TopSet (T : ℝ) (H D : ℝ → ℝ) (n : ℕ) (S : Finset ℝ) :=
  ∀ b, b ∈ S ↔ b ∈ Ico (0:ℝ) T ∧ AtIndex H b n ∧ 0 < D b

theorem top_set (hp : Profile μ T H N) (D : ℝ → ℝ) (n : ℕ) :
    ∃ S : Finset ℝ, TopSet T H D n S := by
  have hf : {b | b ∈ Ico (0:ℝ) T ∧ AtIndex H b n ∧ 0 < D b}.Finite :=
    (zeros_finite hp).subset fun _ hb => ⟨hb.1,hb.2.1.1⟩
  exact ⟨hf.toFinset,fun _ => hf.mem_toFinset⟩

/-- Match the single-period coefficient to the normalized geometric sum. -/
theorem past_eq (hp : Profile μ T H N) (hn : 4 ≤ n) {S : Finset ℝ}
    (hs : TopSet T H D n S) (a : ℝ) :
    past μ T H D n a * (1 - exp (-(μ*beta n*T))) = ∑ b ∈ S, mass μ T H D n a b := by
  classical
  have hμ := hp.mu_pos
  have hβ := beta_pos (show 1 < n by omega)
  have hT := hp.period_pos
  have h : 0 < 1 - exp (-(μ*beta n*T)) :=
    sub_pos.mpr (exp_lt_one_iff.mpr (by exact neg_neg_of_pos (by positivity)))
  unfold past
  rw [finsum_eq_sum_of_support_subset _ (s := S) (by
    intro b hb
    by_contra hne
    have hn' := mt (hs b).mpr hne
    exact hb (ite_eq_right hn')), Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun b hb => ?_
  rw [ite_eq_left ((hs b).mp hb)]
  unfold timeFactor mass weight lag
  rw [inv_div]
  field_simp

theorem past_bound (hp : Profile μ T H N) (D : ℝ → ℝ) (hn : 4 ≤ n) :
    ∃ B : ℝ, 0 < B ∧ ∀ a, past μ T H D n a ≤ B := by
  obtain ⟨S,hs⟩ := top_set hp D n
  have hμ := hp.mu_pos
  have hβ := beta_pos (show 1 < n by omega)
  have hT := hp.period_pos
  have h : 0 < 1 - exp (-(μ*beta n*T)) :=
    sub_pos.mpr (exp_lt_one_iff.mpr (neg_neg_of_pos (by positivity)))
  refine ⟨(1 + ∑ b ∈ S, |weight μ H D b n|) / (1 - exp (-(μ*beta n*T))), by positivity,?_⟩
  intro a
  rw [le_div_iff₀ h,past_eq hp hn hs]
  apply le_add_of_nonneg_of_le zero_le_one
  refine Finset.sum_le_sum fun b _ => ?_
  have he : exp (-(μ*beta n*lag T a b)) ≤ 1 :=
    exp_le_one_iff.mpr (neg_nonpos.mpr
      (mul_nonneg (mul_pos hμ hβ).le (lag_mem hT _ _).1))
  exact (mul_le_mul_of_nonneg_right (le_abs_self _) (exp_pos _).le).trans
    (mul_le_of_le_one_right (abs_nonneg _) he)

/-- Sum all top-order representatives, reserving one more disjoint interval
for a strict zero of the lower order i. -/
theorem one_period (hp : Profile μ T H N) (ho : Offset T H D) (hc : 0 < c)
    (hcut : ∀ b, H b = 0 → 0 < D b → 2*c < D b) (hn : 4 ≤ n) (hK : 0 < K)
    (hi : Strict H D i) (hni : n < 2*i) (hin : i < n) :
    ∃ p E : ℝ, 0 < p ∧ 0 < E ∧
      ∀ᶠ m : ℝ in atTop, ∀ y a : ℝ, D a = 0 → |y-a| ≤ K*m^(-(1/(n:ℝ))) →
        past μ T H D n a * (1 - exp (-(μ*beta n*T))) * m ^ beta n +
          p * m ^ beta i - E * err n m ≤
        ∫ s in y-T..y, strictDensity μ c H D y m s := by
  classical
  have hT := hp.period_pos
  obtain ⟨S,hs⟩ := top_set hp D n
  obtain ⟨u,hu,hui,hDu⟩ := representative hp ho hi
  have hnot : u ∉ S := by
    intro hu'
    have h := ((hs u).mp hu').2.1.2.symm.trans hui.2
    have : 2*n = 2*i := by exact_mod_cast h
    omega
  obtain ⟨δ,_,p,hg,_,hp',_,he⟩ := complete_copy hp ho hc hui (hcut u hui.1 hDu) (by omega)
  have hx := fun b (hb : b ∈ S) => top_copy hp ho hc ((hs b).mp hb).2.1
    (hcut b ((hs b).mp hb).2.1.1 ((hs b).mp hb).2.2) hn hK
  choose! r L hr hL hcopy using hx
  let R := Function.update r u δ
  have hRu : R u = δ := Function.update_self _ _ _
  have hRb (b) (hb : b ∈ S) : R b = r b :=
    Function.update_of_ne (show b ≠ u by rintro rfl; contradiction) _ _
  have hE : 0 ≤ ∑ b ∈ S, L b := Finset.sum_nonneg fun b hb => (hL b hb).le
  refine ⟨p,1 + ∑ b ∈ S, L b,hp',by linarith,?_⟩
  filter_upwards [he, mlarge (show 0 < n by omega) K hg.pos,
    S.eventually_all.mpr hcopy, eventually_ge_atTop 1] with m hcp hδ hcps hm
  intro y a ha hy
  have hm0 : 0 < m := by linarith
  have hfit := hg.fits hp ho hc ha (hy.trans hδ)
  have hu' := (hcp y _ (center_eq hT a u) (by linarith [hfit.1,hg.pos])
    (by linarith [hfit.2,hg.pos])).2
  have hbnd := sum_copies hp ho hc hm0 y a (insert u S) R (by
    intro b hb
    rcases Finset.mem_insert.mp hb with rfl | hb
    · rw [hRu]; exact ⟨hu,hg,hfit⟩
    · rw [hRb b hb]; exact ⟨((hs b).mp hb).1,hr b hb,(hcps b hb y a ha hy).1⟩)
  change (∑ b ∈ insert u S, copyCost μ c H D y m (center T a b) (R b)) ≤ _ at hbnd
  rw [Finset.sum_insert hnot, hRu] at hbnd
  have ht : (∑ b ∈ S, (mass μ T H D n a b * m ^ beta n - L b * err n m)) ≤
      ∑ b ∈ S, copyCost μ c H D y m (center T a b) (R b) := by
    refine Finset.sum_le_sum fun b hb => ?_
    rw [hRb b hb]
    exact (hcps b hb y a ha hy).2
  rw [Finset.sum_sub_distrib, ← Finset.sum_mul, ← Finset.sum_mul, ← past_eq hp hn hs] at ht
  have herr : 0 ≤ err n m := mul_nonneg (by positivity) (log_nonneg hm)
  linarith only [hu',ht,hbnd,herr]

theorem err_ge_one (n : ℕ) (hn : 4 ≤ n) (hm : exp 2 ≤ m) : 1 ≤ err n m := by
  have hm' : 1 ≤ m := (one_le_exp (by norm_num : (0:ℝ) ≤ 2)).trans hm
  have hl := log_le_log (exp_pos _) hm
  rw [log_exp] at hl
  exact one_le_mul_of_one_le_of_one_le
    (one_le_rpow hm' (loss_pos (show 3 ≤ n by omega)).le) (by linarith)

theorem err_step (hμ : 0 < μ) (hT : 0 < T) (hm : 0 < m) (n : ℕ) :
    err n (m * exp (-(μ*T))) ≤ exp (-(μ*T)*loss n) * err n m := by
  have he := log_le_log (mul_pos hm (exp_pos (-(μ*T))))
    (mul_le_of_le_one_right hm.le (exp_le_one_iff.mpr (by exact neg_nonpos.mpr (by positivity))))
  unfold err
  rw [pow_exp hm]
  calc
    _ ≤ m ^ loss n * exp (-(μ*T)*loss n) * log m :=
      mul_le_mul_of_nonneg_left he (by positivity)
    _ = _ := by ring

/-- A geometric error budget absorbs the one-period errors. The bottom
amplitude interval is bounded, so no asymptotics at small amplitudes enter. -/
theorem iterate (hp : Profile μ T H N) (ho : Offset T H D) (hc : 0 < c)
    (hn : 4 ≤ n) (hK : 0 < K) (hi : 0 < beta i)
    {p E : ℝ} (hp' : 0 < p) (hE : 0 < E)
    (hstep : ∀ᶠ m : ℝ in atTop, ∀ y a : ℝ, D a = 0 → |y-a| ≤ K*m^(-(1/(n:ℝ))) →
        past μ T H D n a * (1 - exp (-(μ*beta n*T))) * m ^ beta n +
          p * m ^ beta i - E * err n m ≤
        ∫ s in y-T..y, strictDensity μ c H D y m s) :
    ∃ C > (0:ℝ), ∀ m : ℝ, exp 2 ≤ m → ∀ y a : ℝ, D a = 0 → |y-a| ≤ K*m^(-(1/(n:ℝ))) →
      past μ T H D n a * m ^ beta n + p * m ^ beta i - C * err n m ≤
        strictPast μ c H D y m := by
  have hT := hp.period_pos
  have hμ := hp.mu_pos
  have hβ := beta_pos (show 1 < n by omega)
  have hs := loss_pos (show 3 ≤ n by omega)
  obtain ⟨B,hB,hpB⟩ := past_bound hp D hn
  obtain ⟨M,hM⟩ := eventually_atTop.1 hstep
  let R := max (exp 2) M
  let q := exp (-(μ*T))
  let r := exp (-(μ*T)*loss n)
  have hR : exp 2 ≤ R := le_max_left _ _
  have hR0 : 0 < R := (exp_pos _).trans_le hR
  have hq : 0 < q := exp_pos _
  have hq1 : q < 1 := exp_lt_one_iff.mpr (neg_neg_of_pos (by positivity))
  have hr : 0 < 1-r := sub_pos.mpr (exp_lt_one_iff.mpr
    (mul_neg_of_neg_of_pos (neg_neg_of_pos (by positivity)) hs))
  let C := max (E / (1-r)) (B * (R/q) ^ beta n + p * (R/q) ^ beta i)
  have hC : 0 < C := (div_pos hE hr).trans_le (le_max_left _ _)
  have hCE : E ≤ C * (1-r) := (div_le_iff₀ hr).mp (le_max_left _ _)
  refine ⟨C,hC,?_⟩
  suffices aux : ∀ k : ℕ, ∀ m : ℝ, log m ≤ k * (μ*T) → exp 2 ≤ m →
      ∀ y a : ℝ, D a = 0 → |y-a| ≤ K*m^(-(1/(n:ℝ))) →
      past μ T H D n a * m ^ beta n + p * m ^ beta i - C * err n m ≤
        strictPast μ c H D y m by
    intro m hm
    obtain ⟨k,hk⟩ := exists_nat_gt (log m / (μ*T))
    exact aux k m ((div_lt_iff₀ (mul_pos hμ hT)).mp hk).le hm
  intro k
  induction k with
  | zero =>
    intro m hlog hm
    have h := log_le_log (exp_pos _) hm
    rw [log_exp] at h
    simp only [Nat.cast_zero,zero_mul] at hlog
    linarith
  | succ k ih =>
    intro m hlog hm y a ha hy
    have hm0 := (exp_pos _).trans_le hm
    have he := err_ge_one n hn hm
    by_cases hlow : m*q < R
    · have hu := (lt_div_iff₀ hq).mpr hlow
      have he₁ := mul_le_mul (hpB a) (rpow_le_rpow hm0.le hu.le hβ.le)
        (by positivity) hB.le
      have he₂ := mul_le_mul_of_nonneg_left (rpow_le_rpow hm0.le hu.le hi.le) hp'.le
      have hb : B * (R/q) ^ beta n + p * (R/q) ^ beta i ≤ C := le_max_right _ _
      linarith only [he₁,he₂,hb,le_mul_of_one_le_right hC.le he,nonneg hμ hc hm H D y]
    have hm' : R ≤ m*q := le_of_not_gt hlow
    have hmq := mul_le_of_le_one_right hm0.le hq1.le
    have hlog' : log (m*q) ≤ k * (μ*T) := by
      rw [log_mul hm0.ne' hq.ne',show log q = -(μ*T) from log_exp _]
      rw [Nat.cast_succ] at hlog
      linarith
    have hnear := hy.trans (mul_le_mul_of_nonneg_left
      (rpow_le_rpow_of_nonpos (mul_pos hm0 hq) hmq
        (show -(1/(n:ℝ)) ≤ 0 by exact neg_nonpos.mpr (by positivity))) hK.le)
    have hprev := ih (m*q) hlog' (hR.trans hm') y a ha hnear
    have hfull := hM m ((le_max_right _ _).trans (hm'.trans hmq)) y a ha hy
    have her : E * err n m + C * err n (m*q) ≤ C * err n m := by
      have h1 := mul_le_mul_of_nonneg_right hCE (zero_le_one.trans he)
      have h2 : C * err n (m*q) ≤ C * (r * err n m) :=
        mul_le_mul_of_nonneg_left (err_step hμ hT hm0 n) hC.le
      linarith only [h1,h2]
    have hge : 0 ≤ p * (m*q) ^ beta i := by positivity
    have hpw : (m*q) ^ beta n = m ^ beta n * exp (-(μ*beta n*T)) := by
      unfold q
      rw [pow_exp hm0,show -(μ*T)*beta n = -(μ*beta n*T) by ring]
    rw [hpw] at hprev
    rw [shift hp ho hc y hm0]
    change _ ≤ strictPast μ c H D y (m*q) + _
    linarith only [her,hge,hprev,hfull]

end PastCopies

variable {μ T c K : ℝ} {H D : ℝ → ℝ} {N n : ℕ}

/-- A single choice of cutoff works for all strict zeros and their translates. -/
theorem exists_strict_cutoff (hp : Profile μ T H N) (ho : Offset T H D) :
    ∃ c > (0:ℝ), ∀ b, H b = 0 → 0 < D b → 2*c < D b := by
  have h : ∀ᶠ c : ℝ in 𝓝[>] (0:ℝ), ∀ b ∈ {b | b ∈ Ico (0:ℝ) T ∧ H b = 0},
      0 < D b → 2*c < D b := by
    rw [(PastCopies.zeros_finite hp).eventually_all]
    intro b _
    by_cases hb : 0 < D b
    · filter_upwards [(gt_mem_nhds (show (0:ℝ) < D b / 2 by positivity)).filter_mono
        nhdsWithin_le_nhds] with c hc
      intro _
      linarith
    · exact Eventually.of_forall fun _ hc => (hb hc).elim
  have hpos : ∀ᶠ c : ℝ in 𝓝[>] (0:ℝ), 0 < c := self_mem_nhdsWithin
  obtain ⟨c,hc,hD⟩ := (hpos.and h).exists
  refine ⟨c,hc,?_⟩
  intro b hb hb'
  obtain ⟨k,hk⟩ := PastCopies.center_eq hp.period_pos b 0
  let x := PastCopies.lag T b 0
  have he : x + k • T = b := by
    unfold PastCopies.center at hk
    dsimp [x]
    linarith
  have heH : H x = 0 := by rw [← hp.periodic.zsmul k x, he,hb]
  have heD : D x = D b := by rw [← ho.periodic.zsmul k x, he]
  rw [← heD] at hb' ⊢
  exact hD x ⟨PastCopies.lag_mem hp.period_pos b 0,heH⟩ hb'

/-- Strict peak contribution to the second crossing. The coefficient is evaluated
at the saturated zero, uniformly for endpoints in its shrinking neighborhood. -/
theorem pastEstimate_strictPast (hp : Profile μ T H N) (ho : Offset T H D)
    (hs : LargestStrict H D n) (hn : 3*N+1 ≤ 4*n) (hc : 0 < c)
    (hcut : ∀ b, H b = 0 → 0 < D b → 2*c < D b) (hK : 0 < K) :
    PastEstimate H D (past μ T H D n) n (strictPast μ c H D) K := by
  have h4 : 4 ≤ n := by have := hp.large; omega
  refine ⟨PastCopies.uniform hp ho hc hcut hs.1 (by omega),?_⟩
  intro i hi hni hin
  obtain ⟨p,E,hp',hE,hstep⟩ := PastCopies.one_period hp ho hc hcut h4 hK hi hni hin
  obtain ⟨C,hC,hall⟩ := PastCopies.iterate hp ho hc h4 hK (strict_exponents h4 hni).1 hp' hE hstep
  refine ⟨p,C,hp',hC,?_⟩
  filter_upwards [eventually_ge_atTop (exp 2)] with m hm
  intro y a d j A l ha hy
  have h := hall m hm y a ha.1.saturated hy
  have hm0 := (exp_pos _).trans_le hm
  have hsmall : 0 ≤ C * m ^ (beta n / 2) := by positivity
  unfold PastCopies.err at h
  linarith only [h,hsmall]

/-- A uniform lower perturbation of order m^(beta n/2) can be absorbed
both in the global bound and in the remainder near a match. -/
theorem PastEstimate.of_eventually_ge_sub {P : ℝ → ℝ} {U W : ℝ → ℝ → ℝ} {B : ℝ}
    (hU : PastEstimate H D P n U K) (hn : 1 < n)
    (hW : ∀ᶠ m : ℝ in atTop, ∀ y, U y m - B * m ^ (beta n / 2) ≤ W y m) :
    PastEstimate H D P n W K := by
  obtain ⟨⟨p,hp,hall⟩,hmatch⟩ := hU
  have hβ := beta_pos hn
  have hB : 0 < |B| + 1 := by positivity
  constructor
  · refine ⟨p/2,by positivity,?_⟩
    have he := log_absorbed (s := beta n/2) hβ (by linarith)
      (show 0 < p/2 by positivity) hB 0
    filter_upwards [he,hall,hW,eventually_gt_atTop 0,
        tendsto_log_atTop.eventually (eventually_ge_atTop 1)] with m hm hu hw hm0 hl
    intro y
    have hle := mul_le_mul (show B ≤ |B|+1 by linarith [le_abs_self B])
      (le_mul_of_one_le_right (show 0 ≤ m ^ (beta n/2) by positivity) hl)
      (by positivity) hB.le
    linarith only [hle,hu y,hw y,hm]
  · intro i hi hni hin
    obtain ⟨p',C,hp',hC,he⟩ := hmatch i hi hni hin
    refine ⟨p',C+|B|,hp',by positivity,?_⟩
    filter_upwards [he,hW,eventually_ge_atTop 1] with m hm hw hm1
    intro y a d j A l ha hy
    have hm0 : 0 < m := by linarith
    have h₁ := mul_le_mul_of_nonneg_right (le_abs_self B)
      (show 0 ≤ m ^ (beta n/2) by positivity)
    have h₂ := mul_nonneg (abs_nonneg B)
      (mul_nonneg (rpow_pos_of_pos hm0 (loss n)).le (log_nonneg hm1))
    linarith only [hm y a d j A l ha hy,hw y,h₁,h₂]

/-- Form for a transported cost with an additional, possibly signed, slow part. -/
theorem pastEstimate_of_strictPast (hp : Profile μ T H N) (ho : Offset T H D)
    (hs : LargestStrict H D n) (hn : 3*N+1 ≤ 4*n) (hc : 0 < c)
    (hcut : ∀ b, H b = 0 → 0 < D b → 2*c < D b) (hK : 0 < K)
    {U : ℝ → ℝ → ℝ} {B : ℝ}
    (hU : ∀ᶠ m : ℝ in atTop, ∀ y,
      strictPast μ c H D y m - B * m ^ (beta n / 2) ≤ U y m) :
    PastEstimate H D (past μ T H D n) n U K :=
  (pastEstimate_strictPast hp ho hs hn hc hcut hK).of_eventually_ge_sub
    (by have := hp.large; omega) hU


end PrimePeriod.Crossing
end
