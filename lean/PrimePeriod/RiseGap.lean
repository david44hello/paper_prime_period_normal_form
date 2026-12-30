-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import PrimePeriod.RigidityHeight
public import PrimePeriod.Implicit
public import PrimePeriod.Integral

@[expose] public section
noncomputable section

open Filter Set Real MeasureTheory
open scoped Topology NNReal

namespace PrimePeriod.Rigidity
open PrimePeriod.Crossing

variable {μ T : ℝ} {H D : ℝ → ℝ} {N : ℕ}

private def riseWeight (H : ℝ → ℝ) (t y : ℝ) : ℝ :=
  1 / (√(H y) + (exp (t / 2))⁻¹)

private lemma riseWeight_cont (hc : Continuous H) (t : ℝ) :
    Continuous (riseWeight H t) := by
  unfold riseWeight
  exact continuous_const.div
    ((Real.continuous_sqrt.comp hc).add continuous_const)
    (fun y => by positivity)

private lemma riseWeight_per (hp : Function.Periodic H T) (t : ℝ) :
    Function.Periodic (riseWeight H t) T := by
  intro x
  simp only [riseWeight, hp x]

private lemma rise_factor (hs : Shape μ T H) (hm : Highest H N)
    (z : ℝ) (hz : H z = 0) :
    ∃ d : ℕ, d ≤ N ∧ ∃ g : ℝ → ℝ, AnalyticAt ℝ g z ∧ g z ≠ 0 ∧
      ∀ᶠ y in 𝓝 z, H y = (y - z) ^ (2 * d) * g y := by
  obtain ⟨d, _, hd⟩ := hs.even hz
  have hle := hm.maximal z hz
  rw [hd.2] at hle
  have hle' : 2 * d ≤ 2 * N := by exact_mod_cast hle
  refine ⟨d, by omega, ?_⟩
  have ha := hs.analytic z
  have he : analyticOrderAt H z = ((2 * d : ℕ) : ℕ∞) := hd.2
  have hg : ∃ g : ℝ → ℝ, AnalyticAt ℝ g z ∧ g z ≠ 0 ∧
      ∀ᶠ y in 𝓝 z, H y = (y - z) ^ (2 * d) • g y := by
    first
    | exact ha.analyticOrderAt_eq_natCast.mp he
    | exact (analyticOrderAt_eq_natCast ha).mp he
  simpa only [smul_eq_mul] using hg

private lemma rise_local_power (hs : Shape μ T H) (hm : Highest H N)
    (z : ℝ) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ᶠ y in 𝓝 z, |y - z| ^ N ≤ C * √(H y) := by
  have hsmall : ∀ᶠ y in 𝓝 z, |y - z| < 1 := by
    have hc : Continuous (fun y : ℝ => |y - z|) := by fun_prop
    exact hc.continuousAt.eventually (Iio_mem_nhds (by simp))
  by_cases hz : H z = 0
  · obtain ⟨d, hd, g, hg, hgz, he⟩ := rise_factor hs hm z hz
    let c := |g z| / 2
    have hc : 0 < c := by
      dsimp [c]
      exact half_pos (abs_pos.mpr hgz)
    have hnear : ∀ᶠ y in 𝓝 z, c < |g y| := by
      apply hg.continuousAt.abs.eventually
      exact Ioi_mem_nhds (by dsimp [c]; linarith [abs_pos.mpr hgz])
    refine ⟨max 1 (1 / √c), le_max_left _ _, ?_⟩
    filter_upwards [hsmall, hnear, he] with y hy hyc hye
    have habs : H y = (|y - z| ^ d) ^ 2 * |g y| := by
      calc
        H y = |H y| := (abs_of_nonneg (hs.nonneg y)).symm
        _ = (|y - z| ^ d) ^ 2 * |g y| := by
          rw [hye, abs_mul, abs_pow, ← pow_mul, Nat.mul_comm d 2]
    have hsq : (|y - z| ^ d) ^ 2 * c ≤ H y := by
      rw [habs]
      exact mul_le_mul_of_nonneg_left hyc.le (sq_nonneg _)
    have hh := Real.sqrt_le_sqrt hsq
    rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by positivity)] at hh
    have hsc : 0 < √c := Real.sqrt_pos.2 hc
    calc
      |y - z| ^ N ≤ |y - z| ^ d :=
        pow_le_pow_of_le_one (abs_nonneg _) hy.le hd
      _ ≤ (1 / √c) * √(H y) := by
        rw [one_div, inv_mul_eq_div]
        exact (le_div_iff₀ hsc).2 hh
      _ ≤ max 1 (1 / √c) * √(H y) :=
        mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.sqrt_nonneg _)
  · have hp : 0 < √(H z) :=
      Real.sqrt_pos.2 (lt_of_le_of_ne (hs.nonneg z) (Ne.symm hz))
    let c := √(H z) / 2
    have hc : 0 < c := half_pos hp
    have hnear : ∀ᶠ y in 𝓝 z, c < √(H y) := by
      apply (Real.continuous_sqrt.comp hs.cont).continuousAt.eventually
      exact Ioi_mem_nhds (by dsimp [c]; linarith)
    refine ⟨max 1 (1 / c), le_max_left _ _, ?_⟩
    filter_upwards [hsmall, hnear] with y hy hyc
    calc
      |y - z| ^ N ≤ 1 := pow_le_one₀ (abs_nonneg _) hy.le
      _ ≤ (1 / c) * √(H y) := by
        rw [one_div, inv_mul_eq_div]
        exact (le_div_iff₀ hc).2 (by linarith)
      _ ≤ max 1 (1 / c) * √(H y) :=
        mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.sqrt_nonneg _)

private def riseKernel (k : ℕ) (b z y : ℝ) : ℝ :=
  b / (1 + b * |y - z|) ^ k

private lemma riseKernel_cont (k : ℕ) {b : ℝ} (hb : 0 < b) (z : ℝ) :
    Continuous (riseKernel k b z) := by
  unfold riseKernel
  apply Continuous.div
  · exact continuous_const
  · fun_prop
  · intro y
    positivity

private lemma riseKernel_integral_aux {b z : ℝ} {k : ℕ}
    (hb : 0 < b) (hz : z ∈ Icc 0 T)
    (P : ℝ → ℝ) (B : ℝ)
    (hd : ∀ u : ℝ, 0 ≤ u → HasDerivAt P (b / (1 + b * u) ^ k) u)
    (hp : ∀ u ∈ Icc 0 T, P u - P 0 ≤ B) :
    (∫ y in (0 : ℝ)..T, riseKernel k b z y) ≤ 2 * B := by
  have hc := riseKernel_cont k hb z
  have hl : (∫ y in (0 : ℝ)..z, riseKernel k b z y) = P z - P 0 := by
    have he : (∫ y in (0 : ℝ)..z, riseKernel k b z y) =
        (fun y => -P (z - y)) z - (fun y => -P (z - y)) 0 := by
      refine intervalIntegral.integral_eq_sub_of_hasDerivAt
        (f := fun y => -P (z - y)) ?_ (hc.intervalIntegrable 0 z)
      intro x hx
      rw [uIcc_of_le hz.1] at hx
      have hzx : 0 ≤ z - x := sub_nonneg.2 hx.2
      have ha : |x - z| = z - x := by
        rw [abs_of_nonpos (sub_nonpos.2 hx.2), neg_sub]
      have hdx := ((hd (z - x) hzx).comp x
        ((hasDerivAt_const x z).sub (hasDerivAt_id' x))).neg
      simp [Function.comp_def, riseKernel, ha] at hdx ⊢
      exact hdx
    simpa only [sub_self, sub_zero, neg_sub_neg] using he
  have hr : (∫ y in z..T, riseKernel k b z y) = P (T - z) - P 0 := by
    have he : (∫ y in z..T, riseKernel k b z y) =
        (fun y => P (y - z)) T - (fun y => P (y - z)) z := by
      refine intervalIntegral.integral_eq_sub_of_hasDerivAt
        (f := fun y => P (y - z)) ?_ (hc.intervalIntegrable z T)
      intro x hx
      rw [uIcc_of_le hz.2] at hx
      have hxz : 0 ≤ x - z := sub_nonneg.2 hx.1
      have hdx := (hd (x - z) hxz).comp x
        ((hasDerivAt_id' x).sub (hasDerivAt_const x z))
      simpa [Function.comp_def, riseKernel, abs_of_nonneg hxz] using hdx
    simpa only [sub_self] using he
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (hc.intervalIntegrable 0 z) (hc.intervalIntegrable z T), hl, hr]
  have h1 := hp z hz
  have h2 := hp (T - z) ⟨sub_nonneg.mpr hz.2, sub_le_self T hz.1⟩
  linarith

private lemma riseKernel_integral_one {b z t : ℝ}
    (hb : 1 ≤ b) (hb' : log b ≤ t) (ht : 2 ≤ t)
    (hz : z ∈ Icc 0 T) :
    (∫ y in (0 : ℝ)..T, riseKernel 1 b z y) ≤ 2 * ((1 + T) * t) := by
  have hb0 : 0 < b := lt_of_lt_of_le zero_lt_one hb
  apply riseKernel_integral_aux hb0 hz (fun u => log (1 + b * u)) ((1 + T) * t)
  · intro u hu
    have hd : HasDerivAt (fun x => 1 + b * x) b u := by
      simpa using (((hasDerivAt_id' u).const_mul b).const_add 1)
    simpa only [pow_one] using hd.log (by positivity)
  · intro u hu
    have hu0 := hu.1
    have hT : 0 ≤ T := hu.1.trans hu.2
    have harg : 1 + b * u ≤ b * (1 + T) := by
      nlinarith [mul_le_mul_of_nonneg_left hu.2 hb0.le]
    have hlog := Real.log_le_log (by positivity) harg
    rw [Real.log_mul hb0.ne' (by positivity)] at hlog
    have hlog' := Real.log_le_sub_one_of_pos (show 0 < 1 + T by positivity)
    simp only [mul_zero, add_zero, Real.log_one, sub_zero]
    nlinarith [mul_nonneg hT (show 0 ≤ t - 1 by linarith)]

private lemma riseKernel_integral_two {b z : ℝ}
    (hb : 0 < b) (hz : z ∈ Icc 0 T) :
    (∫ y in (0 : ℝ)..T, riseKernel 2 b z y) ≤ 2 := by
  have he := riseKernel_integral_aux (k := 2) hb hz
    (fun u => -(1 / (1 + b * u))) 1
  rw [mul_one] at he
  apply he
  · intro u hu
    have hd : HasDerivAt (fun x => 1 + b * x) b u := by
      simpa using (((hasDerivAt_id' u).const_mul b).const_add 1)
    have h := ((hasDerivAt_const u (1 : ℝ)).div hd (by positivity)).neg
    simp only [zero_mul, one_mul, zero_sub, neg_div, neg_neg] at h
    exact h
  · intro u hu
    have hu0 := hu.1
    have hp : 0 < 1 / (1 + b * u) := by positivity
    simp only [mul_zero, add_zero, div_one]
    linarith

private lemma rise_power_bound (N : ℕ) (hN : 0 < N) {u : ℝ} (hu : 0 ≤ u) :
    (1 + u) ^ (if N = 1 then 1 else 2) ≤ 4 * (1 + u ^ N) := by
  split_ifs with h
  · subst N
    simp only [pow_one]
    linarith
  · have hn : 2 ≤ N := by omega
    by_cases hu1 : u ≤ 1
    · have hp := pow_le_pow_left₀ (show 0 ≤ 1 + u by linarith)
        (show 1 + u ≤ 2 by linarith) 2
      nlinarith [pow_nonneg hu N]
    · have hu' : 1 ≤ u := le_of_not_ge hu1
      have hp : u ^ 2 ≤ u ^ N := pow_le_pow_right₀ hu' hn
      nlinarith [sq_nonneg (u - 1)]

private lemma rise_scale {t : ℝ} (hN : 0 < N) :
    exp (t / (2 * (N : ℝ))) ^ N = exp (t / 2) := by
  have hn : (0 : ℝ) < N := by exact_mod_cast hN
  rw [← Real.exp_nat_mul]
  congr 1
  field_simp

private lemma rise_scale_ratio {t : ℝ} (hN : 0 < N) :
    exp (t / 2) / exp (t / (2 * (N : ℝ))) = exp (rate N * t) := by
  have hn : (0 : ℝ) < N := by exact_mod_cast hN
  rw [← Real.exp_sub]
  congr 1
  unfold rate
  field_simp
  <;> ring

private lemma rise_kernel_majorizes {t y z C : ℝ}
    (hN : 0 < N) (hC : 1 ≤ C)
    (hy : |y - z| ^ N ≤ C * √(H y)) :
    riseWeight H t y ≤
      (4 * C * (exp (t / 2) / exp (t / (2 * (N : ℝ))))) *
        riseKernel (if N = 1 then 1 else 2) (exp (t / (2 * (N : ℝ)))) z y := by
  let a := exp (t / 2)
  let b := exp (t / (2 * (N : ℝ)))
  let k : ℕ := if N = 1 then 1 else 2
  have ha : 0 < a := Real.exp_pos _
  have hb : 0 < b := Real.exp_pos _
  have hc : 0 < C := by linarith
  have hbN : b ^ N = a := rise_scale hN
  have hp : (1 + b * |y - z|) ^ k ≤ 4 * C * a * (√(H y) + a⁻¹) := by
    calc
      (1 + b * |y - z|) ^ k
          ≤ 4 * (1 + (b * |y - z|) ^ N) :=
        rise_power_bound N hN (by positivity)
      _ = 4 * (1 + a * |y - z| ^ N) := by rw [mul_pow, hbN]
      _ ≤ 4 * (1 + a * (C * √(H y))) := by
        gcongr
      _ ≤ 4 * C * a * (√(H y) + a⁻¹) := by
        rw [mul_add (4 * C * a), mul_assoc (4 * C) a a⁻¹, mul_inv_cancel₀ ha.ne']
        linarith
  change 1 / (√(H y) + a⁻¹) ≤
    (4 * C * (a / b)) * (b / (1 + b * |y - z|) ^ k)
  calc
    1 / (√(H y) + a⁻¹) ≤ (4 * C * a) / (1 + b * |y - z|) ^ k := by
      apply (div_le_div_iff₀ (by positivity) (by positivity)).2
      simpa only [one_mul] using hp
    _ = (4 * C * (a / b)) * (b / (1 + b * |y - z|) ^ k) := by
      rw [← mul_div_assoc, mul_assoc (4 * C) (a / b), div_mul_cancel₀ _ hb.ne']

private def RiseMajor (T : ℝ) (H : ℝ → ℝ) (N : ℕ) (S : Set ℝ) : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ t : ℝ, 2 ≤ t →
    ∃ f : ℝ → ℝ, Continuous f ∧ (∀ y, 0 ≤ f y) ∧
      (∀ y ∈ S, riseWeight H t y ≤ f y) ∧
      (∫ y in (0 : ℝ)..T, f y) ≤ C * size N t

private lemma rise_size_nonneg {t : ℝ} (ht : 2 ≤ t) :
    0 ≤ size N t := by
  unfold size
  split_ifs
  · linarith
  · exact (exp_pos _).le

private lemma riseMajor_empty (T : ℝ) (H : ℝ → ℝ) (N : ℕ) :
    RiseMajor T H N ∅ := by
  refine ⟨1, zero_lt_one, fun t ht => ⟨fun _ => 0, continuous_const,
    fun _ => le_rfl, ?_, ?_⟩⟩
  · simp
  · simpa using (rise_size_nonneg (N := N) ht)

private lemma riseMajor_mono {S U : Set ℝ} (h : RiseMajor T H N U)
    (hs : S ⊆ U) : RiseMajor T H N S := by
  obtain ⟨C, hC, h⟩ := h
  refine ⟨C, hC, fun t ht => ?_⟩
  obtain ⟨f, hf, hp, hb, hi⟩ := h t ht
  exact ⟨f, hf, hp, fun y hy => hb y (hs hy), hi⟩

private lemma riseMajor_union {S U : Set ℝ} (hS : RiseMajor T H N S)
    (hU : RiseMajor T H N U) : RiseMajor T H N (S ∪ U) := by
  obtain ⟨C, hC, hS⟩ := hS
  obtain ⟨B, hB, hU⟩ := hU
  refine ⟨C + B, add_pos hC hB, fun t ht => ?_⟩
  obtain ⟨f, hf, hfp, hfb, hfi⟩ := hS t ht
  obtain ⟨g, hg, hgp, hgb, hgi⟩ := hU t ht
  refine ⟨fun y => f y + g y, hf.add hg,
    fun y => add_nonneg (hfp y) (hgp y), ?_, ?_⟩
  · intro y hy
    rcases hy with hy | hy
    · exact (hfb y hy).trans (le_add_of_nonneg_right (hgp y))
    · exact (hgb y hy).trans (le_add_of_nonneg_left (hfp y))
  · rw [intervalIntegral.integral_add (hf.intervalIntegrable _ _)
      (hg.intervalIntegrable _ _), add_mul]
    exact add_le_add hfi hgi

private lemma riseMajor_local (hs : Shape μ T H) (hm : Highest H N)
    (z : ℝ) (hz : z ∈ Icc 0 T) :
    ∃ U : Set ℝ, IsOpen U ∧ z ∈ U ∧ RiseMajor T H N U := by
  obtain ⟨C, hC, hnear⟩ := rise_local_power hs hm z
  obtain ⟨U, hU, ho, hzu⟩ := mem_nhds_iff.mp hnear
  have hT := hs.period_pos
  have hc : 0 < C := by linarith
  refine ⟨U, ho, hzu, 4 * C * (2 * (1 + T)), by positivity, ?_⟩
  intro t ht
  let a := exp (t / 2)
  let b := exp (t / (2 * (N : ℝ)))
  let k : ℕ := if N = 1 then 1 else 2
  let A := 4 * C * (a / b)
  have ha : 0 < a := exp_pos _
  have hb : 0 < b := exp_pos _
  have hA : 0 < A := by dsimp [A]; positivity
  have hk := riseKernel_cont k hb z
  refine ⟨fun y => A * riseKernel k b z y, continuous_const.mul hk, ?_, ?_, ?_⟩
  · intro y
    unfold riseKernel
    positivity
  · intro y hy
    exact rise_kernel_majorizes hm.positive hC (hU hy)
  · rw [intervalIntegral.integral_const_mul]
    by_cases hn : N = 1
    · have he : b = a := by simp [b, a, hn]
      have hb1 : 1 ≤ b := by
        rw [he]
        exact Real.one_le_exp_iff.2 (by linarith)
      have hlog : log b ≤ t := by
        rw [he]
        dsimp [a]
        rw [Real.log_exp]
        linarith
      have hi : (∫ y in (0 : ℝ)..T, riseKernel k b z y) ≤
          2 * ((1 + T) * t) := by
        simpa only [k, if_pos hn] using riseKernel_integral_one hb1 hlog ht hz
      have hAe : A = 4 * C := by
        dsimp [A]
        rw [he, div_self ha.ne', mul_one]
      calc
        A * (∫ y in (0 : ℝ)..T, riseKernel k b z y)
            ≤ A * (2 * ((1 + T) * t)) :=
          mul_le_mul_of_nonneg_left hi hA.le
        _ = 4 * C * (2 * (1 + T)) * size N t := by
          rw [hAe, size, if_pos hn]
          ring
    · have hi : (∫ y in (0 : ℝ)..T, riseKernel k b z y) ≤ 2 := by
        simpa only [k, if_neg hn] using riseKernel_integral_two hb hz
      have he : a / b = size N t := by
        rw [size, if_neg hn]
        exact rise_scale_ratio hm.positive
      calc
        A * (∫ y in (0 : ℝ)..T, riseKernel k b z y) ≤ A * 2 :=
          mul_le_mul_of_nonneg_left hi hA.le
        _ ≤ A * (2 * (1 + T)) :=
          mul_le_mul_of_nonneg_left (by linarith) hA.le
        _ = 4 * C * (2 * (1 + T)) * size N t := by
          dsimp only [A]
          rw [he]
          ring

private lemma riseMajor_compact (hs : Shape μ T H) (hm : Highest H N) :
    RiseMajor T H N (Icc 0 T) := by
  classical
  have hloc (z : ℝ) : ∃ U : Set ℝ, IsOpen U ∧
      (z ∈ Icc 0 T → z ∈ U) ∧ RiseMajor T H N U := by
    by_cases hz : z ∈ Icc 0 T
    · obtain ⟨U, ho, hzu, hU⟩ := riseMajor_local hs hm z hz
      exact ⟨U, ho, fun _ => hzu, hU⟩
    · exact ⟨∅, isOpen_empty, fun h => (hz h).elim, riseMajor_empty _ _ _⟩
  choose U ho hz hU using hloc
  have hcover : Icc 0 T ⊆ ⋃ z : ℝ, U z := by
    intro z h
    exact mem_iUnion.mpr ⟨z, hz z h⟩
  obtain ⟨s, hs'⟩ := isCompact_Icc.elim_finite_subcover U ho hcover
  have hfin (r : Finset ℝ) : RiseMajor T H N (⋃ z ∈ r, U z) := by
    induction r using Finset.induction_on with
    | empty =>
        simpa using riseMajor_empty T H N
    | @insert a r ha ih =>
        apply riseMajor_mono (riseMajor_union (hU a) ih)
        intro x hx
        obtain ⟨z, hx⟩ := mem_iUnion.mp hx
        obtain ⟨hzr, hx⟩ := mem_iUnion.mp hx
        rcases Finset.mem_insert.mp hzr with h | h
        · subst z
          exact Or.inl hx
        · exact Or.inr (mem_iUnion.mpr ⟨z, mem_iUnion.mpr ⟨h, hx⟩⟩)
  exact riseMajor_mono (hfin s) hs'

private lemma rise_period_integral {f : ℝ → ℝ} (hf : Continuous f)
    (hp : Function.Periodic f T) (b : ℝ) :
    (∫ y in b..b + T, f y) = ∫ y in (0 : ℝ)..T, f y := by
  have he : (∫ y in b..b + T, f y) = ∫ y in (0 : ℝ)..0 + T, f y := by
    first
    | exact hp.intervalIntegral_add_eq b 0
    | exact hp.intervalIntegral_add_eq hf.locallyIntegrable b 0
    | exact hp.intervalIntegral_add_eq b 0 hf.locallyIntegrable
  simpa only [zero_add] using he

private lemma rise_passage (hs : Shape μ T H) (hm : Highest H N) :
    ∃ C : ℝ, 0 < C ∧ ∀ t : ℝ, 2 ≤ t → ∀ b : ℝ,
      (∫ y in b..b + T, riseWeight H t y) ≤ C * size N t := by
  obtain ⟨C, hC, h⟩ := riseMajor_compact hs hm
  refine ⟨C, hC, fun t ht b => ?_⟩
  obtain ⟨f, hf, _, hbound, hi⟩ := h t ht
  have hw := riseWeight_cont hs.cont t
  rw [rise_period_integral hw (riseWeight_per hs.periodic t) b]
  exact (intervalIntegral.integral_mono_on hs.period_pos.le
    (hw.intervalIntegrable _ _) (hf.intervalIntegrable _ _) hbound).trans hi

private lemma rise_residue (hs : Shape μ T H) (hd : Corners T H D)
    (t a : ℝ) :
    ∃ b : ℝ, H (b + T) = H a ∧ D (b + T) = D a ∧
      exp t ≤ exp (μ * b) ∧ exp (μ * (b + T)) ≤ exp (2 * μ * T) * exp t := by
  obtain ⟨n, hn, _⟩ := existsUnique_add_zsmul_mem_Ico hs.period_pos a (t / μ)
  let b := a + n • T
  have hb1 : t / μ ≤ b := hn.1
  have hb2 : b < t / μ + T := hn.2
  have hm := hs.mu_pos
  have hbt : t ≤ μ * b := by
    have h := (div_le_iff₀ hm).mp hb1
    linarith
  have hbt' : μ * (b + T) ≤ 2 * μ * T + t := by
    have h : b - T < t / μ := by linarith
    have h' := (lt_div_iff₀ hm).mp h
    linarith
  refine ⟨b, ?_, ?_, Real.exp_le_exp.mpr hbt, ?_⟩
  · rw [hs.periodic b]
    exact hs.periodic.zsmul n a
  · rw [hd.periodic b]
    exact hd.periodic.zsmul n a
  · rw [← Real.exp_add]
    exact Real.exp_le_exp.mpr hbt'

private lemma rise_periodize (hT : 0 < T) (w : ℝ → ℝ)
    (hw : w T = w 0) {K : ℝ} (hK : 0 ≤ K)
    (hl : ∀ x y : ℝ, 0 ≤ x → x ≤ y → y ≤ T →
      |w y - w x| ≤ K * (y - x)) :
    ∃ v : ℝ → ℝ, Loop T v ∧ ∀ x ∈ Icc 0 T, v x = w x := by
  classical
  have hex (x : ℝ) : ∃ n : ℤ, x + n • T ∈ Ico 0 T := by
    simpa using (existsUnique_add_zsmul_mem_Ico hT x 0).exists
  choose n hn using hex
  let r : ℝ → ℝ := fun x => x + n x • T
  have hr (x : ℝ) : r x ∈ Ico 0 T := hn x
  have hr_eq (x : ℝ) : r x = x + (n x : ℝ) * T := by
    simp [r, zsmul_eq_mul]
  have huniq (x : ℝ) (m : ℤ) (hm : x + m • T ∈ Ico 0 T) :
      n x = m := by
    apply (existsUnique_add_zsmul_mem_Ico hT x 0).unique
    · simpa using hn x
    · simpa using hm
  have hrper (x : ℝ) : r (x + T) = r x := by
    have he : x + T + (n x - 1) • T = r x := by
      rw [hr_eq]
      simp only [zsmul_eq_mul, Int.cast_sub, Int.cast_one]
      ring
    have hn' : n (x + T) = n x - 1 := by
      apply huniq
      rw [he]
      exact hr x
    change x + T + n (x + T) • T = r x
    rw [hn', he]
  have hrzero (x : ℝ) (hx : x ∈ Ico 0 T) : r x = x := by
    have hn' : n x = 0 := huniq x 0 (by simpa using hx)
    simp [r, hn']
  let v := fun x => w (r x)
  have hvper : Function.Periodic v T := by
    intro x
    simp only [v, hrper]
  have hvl (x y : ℝ) (hxy : x ≤ y) : |v y - v x| ≤ K * (y - x) := by
    have hrx := hr x
    have hry := hr y
    have hnle : n y ≤ n x := by
      by_contra! h
      have h' : (n x : ℝ) + 1 ≤ (n y : ℝ) := by exact_mod_cast h
      have hmul := mul_le_mul_of_nonneg_right h' hT.le
      have h1 := hrx.1
      have h2 := hry.2
      rw [hr_eq] at h1 h2
      linarith
    rcases hnle.eq_or_lt with he | he
    · have hrxy : r y - r x = y - x := by
        rw [hr_eq, hr_eq, he]
        ring
      have horder : r x ≤ r y := by linarith
      change |w (r y) - w (r x)| ≤ _
      exact (hl _ _ hrx.1 horder hry.2.le).trans (by rw [hrxy])
    · have h' : (n y : ℝ) + 1 ≤ (n x : ℝ) := by exact_mod_cast he
      have hmul := mul_le_mul_of_nonneg_right h' hT.le
      have hlen : (r y - 0) + (T - r x) ≤ y - x := by
        rw [hr_eq, hr_eq]
        linarith
      have hleft := hl 0 (r y) le_rfl hry.1 hry.2.le
      have hright := hl (r x) T hrx.1 hrx.2.le le_rfl
      change |w (r y) - w (r x)| ≤ _
      calc
        |w (r y) - w (r x)| =
            |(w (r y) - w 0) + (w T - w (r x))| := by rw [hw]; ring_nf
        _ ≤ |w (r y) - w 0| + |w T - w (r x)| := abs_add_le _ _
        _ ≤ K * (r y - 0) + K * (T - r x) := add_le_add hleft hright
        _ ≤ K * (y - x) := by
          rw [← mul_add]
          exact mul_le_mul_of_nonneg_left hlen hK
  refine ⟨v, ⟨hvper, ⟨⟨K, hK⟩, ?_⟩⟩, ?_⟩
  · apply lipschitzWith_iff_dist_le_mul.mpr
    intro x y
    simp only [Real.dist_eq, NNReal.coe_mk]
    rcases le_total x y with h | h
    · rw [abs_sub_comm, abs_sub_comm x y, abs_of_nonneg (sub_nonneg.mpr h)]
      exact hvl x y h
    · rw [abs_of_nonneg (sub_nonneg.mpr h)]
      exact hvl y x h
  · intro x hx
    rcases hx.2.eq_or_lt with h | h
    · subst x
      have h0 := hrzero 0 ⟨le_rfl, hT⟩
      have hT' : r T = 0 := by simpa [h0] using hrper 0
      simp only [v, hT', hw]
    · simp only [v, hrzero x ⟨hx.1, h⟩]

private def riseClock (f : ℝ → ℝ) (b y : ℝ) : ℝ :=
  ∫ u in b..y, 1 / f u

private lemma riseClock_deriv {f : ℝ → ℝ} (hf : Continuous f)
    (hp : ∀ y, 0 < f y) (b y : ℝ) :
    HasDerivAt (riseClock f b) (1 / f y) y := by
  have hg : Continuous (fun u => 1 / f u) :=
    continuous_const.div hf (fun u => (hp u).ne')
  exact intervalIntegral.integral_hasDerivAt_right
    (hg.intervalIntegrable b y) (hg.stronglyMeasurableAtFilter volume (𝓝 y))
    hg.continuousAt

private lemma riseClock_mono {f : ℝ → ℝ} (hf : Continuous f)
    (hp : ∀ y, 0 < f y) (b : ℝ) :
    StrictMono (riseClock f b) := by
  apply strictMono_of_deriv_pos
  intro y
  rw [(riseClock_deriv hf hp b y).deriv]
  exact one_div_pos.mpr (hp y)

private lemma riseClock_lower {f : ℝ → ℝ} (hf : Continuous f)
    (hp : ∀ y, 0 < f y) {b K : ℝ} (hK : 0 < K)
    (hbound : ∀ y ∈ Icc b (b + T), f y ≤ K)
    {x y : ℝ} (hx : b ≤ x) (hxy : x ≤ y) (hy : y ≤ b + T) :
    y - x ≤ K * (riseClock f b y - riseClock f b x) := by
  have hg : Continuous (fun u => 1 / f u) :=
    continuous_const.div hf (fun u => (hp u).ne')
  have hconst : Continuous (fun _ : ℝ => 1 / K) := continuous_const
  have hmono : (∫ _ in x..y, 1 / K) ≤ ∫ u in x..y, 1 / f u := by
    apply intervalIntegral.integral_mono_on hxy
      (hconst.intervalIntegrable _ _) (hg.intervalIntegrable _ _)
    intro u hu
    exact one_div_le_one_div_of_le (hp u)
      (hbound u ⟨hx.trans hu.1, hu.2.trans hy⟩)
  have he : riseClock f b y - riseClock f b x = ∫ u in x..y, 1 / f u := by
    unfold riseClock
    have hadd : (∫ u in b..x, 1 / f u) + (∫ u in x..y, 1 / f u) =
        ∫ u in b..y, 1 / f u :=
      intervalIntegral.integral_add_adjacent_intervals
        (hg.intervalIntegrable b x) (hg.intervalIntegrable x y)
    linarith
  rw [intervalIntegral.integral_const, smul_eq_mul, ← he] at hmono
  rw [← mul_div_assoc, mul_one] at hmono
  rw [mul_comm K]
  exact (div_le_iff₀ hK).mp hmono

private lemma rise_inverse_deriv {F p : ℝ → ℝ} {x d : ℝ}
    (hp : ContinuousAt p x) (hF : HasDerivAt F d (p x)) (hd : d ≠ 0)
    (he : ∀ᶠ y in 𝓝 x, F (p y) = y) :
    HasDerivAt p d⁻¹ x := by
  exact HasDerivAt.of_local_left_inverse hp hF hd he

private lemma rise_arc {f : ℝ → ℝ} (hT : 0 < T)
    (hf : Continuous f) (hp : ∀ y, 0 < f y) (b : ℝ)
    (hs : riseClock f b (b + T) ≤ T) :
    ∃ v : ℝ → ℝ, Loop T v ∧
      (∀ x ∈ Ioo 0 (riseClock f b (b + T)),
        Y v x ∈ Icc b (b + T) ∧ deriv (Y v) x = f (Y v x)) ∧
      (∀ x ∈ Ioo (riseClock f b (b + T)) T,
        Y v x = b + T ∧ deriv (Y v) x = 0) := by
  classical
  let F := riseClock f b
  let s := F (b + T)
  have hF : StrictMono F := riseClock_mono hf hp b
  have hcF : Continuous F := continuous_iff_continuousAt.mpr
    (fun y => (riseClock_deriv hf hp b y).continuousAt)
  have hF0 : F b = 0 := by simp [F, riseClock]
  have hs0 : 0 < s := by
    rw [← hF0]
    exact hF (by linarith : b < b + T)
  have hsT : s ≤ T := hs
  let p := fun x : ℝ => Function.invFun F (min x s)
  have hFp (x : ℝ) (hx : 0 ≤ x) : F (p x) = min x s := by
    have hmem : min x s ∈ Icc (F b) (F (b + T)) := by
      rw [hF0]
      exact ⟨le_min hx hs0.le, min_le_right _ _⟩
    have him := intermediate_value_Icc (show b ≤ b + T by linarith)
      hcF.continuousOn hmem
    obtain ⟨u, _, hu⟩ := him
    exact Function.invFun_eq ⟨u, hu⟩
  have hpI (x : ℝ) (hx : 0 ≤ x) : p x ∈ Icc b (b + T) := by
    constructor
    · apply hF.le_iff_le.mp
      rw [hF0, hFp x hx]
      exact le_min hx hs0.le
    · apply hF.le_iff_le.mp
      rw [hFp x hx]
      exact min_le_right _ _
  have hpmono (x y : ℝ) (hx : 0 ≤ x) (hxy : x ≤ y) : p x ≤ p y := by
    apply hF.le_iff_le.mp
    rw [hFp x hx, hFp y (hx.trans hxy)]
    exact min_le_min_right s hxy
  obtain ⟨u, hu, hmax⟩ := isCompact_Icc.exists_isMaxOn
    (nonempty_Icc.mpr (show b ≤ b + T by linarith)) hf.continuousOn
  let K := f u
  have hK : 0 < K := hp u
  have hbound : ∀ y ∈ Icc b (b + T), f y ≤ K := fun y hy => hmax hy
  have hpl (x y : ℝ) (hx : 0 ≤ x) (hxy : x ≤ y) :
      p y - p x ≤ K * (y - x) := by
    have hy := hx.trans hxy
    have h := riseClock_lower hf hp hK hbound
      (hpI x hx).1 (hpmono x y hx hxy) (hpI y hy).2
    change p y - p x ≤ K * (F (p y) - F (p x)) at h
    rw [hFp x hx, hFp y hy] at h
    apply h.trans
    apply mul_le_mul_of_nonneg_left _ hK.le
    rcases le_total y s with hys | hys
    · rw [min_eq_left hys, min_eq_left (hxy.trans hys)]
    · rw [min_eq_right hys]
      rcases le_total x s with hxs | hxs
      · rw [min_eq_left hxs]
        linarith
      · rw [min_eq_right hxs]
        linarith
  have hp0 : p 0 = b := by
    apply hF.injective
    rw [hFp 0 le_rfl, min_eq_left hs0.le, hF0]
  have hplateau (x : ℝ) (hx : s ≤ x) : p x = b + T := by
    apply hF.injective
    rw [hFp x (hs0.le.trans hx), min_eq_right hx]
  let w := fun x => p x - x
  have hw : w T = w 0 := by
    simp only [w, hplateau T hsT, hp0]
    ring
  have hl (x y : ℝ) (hx : 0 ≤ x) (hxy : x ≤ y) (_ : y ≤ T) :
      |w y - w x| ≤ (K + 1) * (y - x) := by
    have h1 := hpl x y hx hxy
    have h2 := hpmono x y hx hxy
    have h3 := mul_nonneg hK.le (sub_nonneg.mpr hxy)
    dsimp only [w]
    rw [abs_le]
    constructor <;> linarith
  obtain ⟨v, hv, hvw⟩ := rise_periodize hT w hw
    (show 0 ≤ K + 1 by positivity) hl
  have hY (x : ℝ) (hx : x ∈ Icc 0 T) : Y v x = p x := by
    rw [Y, hvw x hx]
    dsimp only [w]
    ring
  obtain ⟨L, hL⟩ := lipY hv
  refine ⟨v, hv, ?_, ?_⟩
  · intro x hx
    change x ∈ Ioo 0 s at hx
    have hxi : x ∈ Icc 0 T := ⟨hx.1.le, hx.2.le.trans hsT⟩
    refine ⟨by rw [hY x hxi]; exact hpI x hx.1.le, ?_⟩
    have he : ∀ᶠ y in 𝓝 x, F (Y v y) = y := by
      filter_upwards [Ioo_mem_nhds hx.1 hx.2] with y hy
      rw [hY y ⟨hy.1.le, hy.2.le.trans hsT⟩, hFp y hy.1.le, min_eq_left hy.2.le]
    have hd := rise_inverse_deriv hL.continuous.continuousAt
      (riseClock_deriv hf hp b (Y v x))
      (one_div_ne_zero (hp (Y v x)).ne') he
    simpa using hd.deriv
  · intro x hx
    change x ∈ Ioo s T at hx
    have he : Y v =ᶠ[𝓝 x] fun _ => b + T := by
      filter_upwards [Ioo_mem_nhds hx.1 hx.2] with y hy
      rw [hY y ⟨hs0.le.trans hy.1.le, hy.2.le⟩, hplateau y hy.1.le]
    exact ⟨he.eq_of_nhds, he.deriv_eq.trans (hasDerivAt_const x (b + T)).deriv⟩

private def riseSpeed (μ : ℝ) (H : ℝ → ℝ) (t y : ℝ) : ℝ :=
  exp (μ * y) * √(H y) + exp (t / 2)

private lemma riseSpeed_cont (hc : Continuous H) (μ t : ℝ) :
    Continuous (riseSpeed μ H t) := by
  unfold riseSpeed
  fun_prop

private lemma riseSpeed_pos (μ : ℝ) (H : ℝ → ℝ) (t y : ℝ) :
    0 < riseSpeed μ H t y := by
  unfold riseSpeed
  positivity

private lemma rise_time_bounds (hs : Shape μ T H)
    {t b C : ℝ} (ht : 2 ≤ t) (hb : exp t ≤ exp (μ * b))
    (hpass : (∫ y in b..b + T, riseWeight H t y) ≤ C * size N t) :
    let s := riseClock (riseSpeed μ H t) b (b + T)
    0 < s ∧ s ≤ T / 2 ∧ s * exp (t / 2) ≤ T ∧ s * exp t ≤ C * size N t := by
  let f := riseSpeed μ H t
  let s := riseClock f b (b + T)
  let u := exp (t / 2)
  have hu : 0 < u := exp_pos _
  have hR := exp_pos t
  have hT := hs.period_pos
  have hm := hs.mu_pos
  have hf : Continuous f := riseSpeed_cont hs.cont μ t
  have hp : ∀ y, 0 < f y := riseSpeed_pos μ H t
  have hg : Continuous (fun y => 1 / f y) :=
    continuous_const.div hf (fun y => (hp y).ne')
  have hbt : b ≤ b + T := by linarith
  have hs0 : 0 < s := by
    have h := riseClock_mono hf hp b (show b < b + T by linarith)
    simpa [s, riseClock] using h
  have hsu : s * u ≤ T := by
    have hc : Continuous (fun _ : ℝ => 1 / u) := continuous_const
    have h : (∫ y in b..b + T, 1 / f y) ≤ ∫ _ in b..b + T, 1 / u := by
      apply intervalIntegral.integral_mono_on hbt
        (hg.intervalIntegrable _ _) (hc.intervalIntegrable _ _)
      intro y _
      apply one_div_le_one_div_of_le hu
      exact le_add_of_nonneg_left (mul_nonneg (exp_pos _).le (sqrt_nonneg _))
    rw [intervalIntegral.integral_const, smul_eq_mul, add_sub_cancel_left,
      ← mul_div_assoc, mul_one] at h
    exact (le_div_iff₀ hu).mp h
  have hu2 : 2 ≤ u := by
    dsimp only [u]
    linarith [Real.add_one_le_exp (t / 2)]
  have hs2 : s ≤ T / 2 := by
    nlinarith [mul_le_mul_of_nonneg_left hu2 hs0.le]
  refine ⟨hs0, hs2, hsu, ?_⟩
  have hw := riseWeight_cont hs.cont t
  have hcomp : (∫ y in b..b + T, (exp t) * (1 / f y)) ≤
      ∫ y in b..b + T, riseWeight H t y := by
    apply intervalIntegral.integral_mono_on hbt
      ((continuous_const.mul hg).intervalIntegrable _ _) (hw.intervalIntegrable _ _)
    intro y hy
    have hby : exp t ≤ exp (μ * y) :=
      hb.trans (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hy.1 hm.le))
    have he : exp t * u⁻¹ = u := by
      dsimp only [u]
      rw [← Real.exp_neg, ← Real.exp_add]
      congr 1
      ring
    have hden : exp t * (√(H y) + u⁻¹) ≤ f y := by
      rw [mul_add, he]
      exact add_le_add_left
        (mul_le_mul_of_nonneg_right hby (Real.sqrt_nonneg _)) _
    change exp t * (1 / f y) ≤ 1 / (√(H y) + u⁻¹)
    rw [← mul_div_assoc, mul_one]
    apply (div_le_div_iff₀ (hp y) (by positivity)).2
    simpa only [one_mul] using hden
  rw [intervalIntegral.integral_const_mul] at hcomp
  change s * exp t ≤ C * size N t
  rw [mul_comm]
  exact hcomp.trans hpass

private lemma rise_exp_error {t B x y : ℝ}
    (hm : 0 < μ) (hB : 0 < B) (hx : 0 ≤ x)
    (hxt : x * exp (t / 2) ≤ T)
    (hy : exp (μ * y) ≤ B * exp t) :
    0 ≤ exp (μ * y) - exp (μ * (y - x)) ∧
    exp (μ * y) - exp (μ * (y - x)) ≤ B * μ * T * exp (t / 2) := by
  have hmx := mul_nonneg hm.le hx
  have he : exp (μ * y) - exp (μ * (y - x)) =
      exp (μ * y) * (1 - exp (-(μ * x))) := by
    rw [mul_sub (exp (μ * y)), mul_one, ← Real.exp_add]
    rw [show μ * y + -(μ * x) = μ * (y - x) by ring]
  have hu : exp (t / 2) * exp (t / 2) = exp t := by
    rw [← Real.exp_add]
    congr 1
    ring
  constructor
  · apply sub_nonneg.mpr
    apply Real.exp_le_exp.mpr
    exact mul_le_mul_of_nonneg_left (sub_le_self _ hx) hm.le
  · rw [he]
    have hsmall : 1 - exp (-(μ * x)) ≤ μ * x := by
      linarith [Real.add_one_le_exp (-(μ * x))]
    calc
      exp (μ * y) * (1 - exp (-(μ * x)))
          ≤ exp (μ * y) * (μ * x) :=
        mul_le_mul_of_nonneg_left hsmall (exp_pos _).le
      _ ≤ B * exp t * (μ * x) := mul_le_mul_of_nonneg_right hy hmx
      _ = B * μ * (x * exp (t / 2)) * exp (t / 2) := by
        rw [← hu]
        ring
      _ ≤ B * μ * T * exp (t / 2) := by
        gcongr

private def riseCostConst (μ T B Q : ℝ) : ℝ :=
  (1 + B * μ * T * Q) ^ 2 / 2 + B * Q

private lemma rise_density_fast {v : ℝ → ℝ} {t B Q x : ℝ}
    (hm : 0 < μ) (hT : 0 < T) (hB : 0 < B) (hQ : 0 < Q)
    (hx : 0 ≤ x) (hxt : x * exp (t / 2) ≤ T)
    (hy : exp (μ * Y v x) ≤ B * exp t)
    (hh : √(H (Y v x)) ≤ Q) (hd : D (Y v x) ≤ Q)
    (hp : deriv (Y v) x = riseSpeed μ H t (Y v x)) :
    density μ H D v x ≤ riseCostConst μ T B Q * exp t := by
  let y := Y v x
  let u := exp (t / 2)
  have hu : 0 < u := exp_pos _
  have hu2 : u ^ 2 = exp t := by
    dsimp only [u]
    rw [sq, ← Real.exp_add]
    congr 1
    ring
  have hM : M μ v x = exp (μ * (y - x)) := by
    dsimp only [M, y, Y]
    rw [add_sub_cancel_left]
  obtain ⟨he0, he⟩ := rise_exp_error hm hB hx hxt hy
  have hm' : M μ v x ≤ B * exp t := by
    rw [hM]
    exact (sub_nonneg.mp he0).trans hy
  have hmp : 0 ≤ M μ v x := (exp_pos _).le
  have hdiff : deriv (Y v) x - M μ v x * √(H y) =
      u + (exp (μ * y) - exp (μ * (y - x))) * √(H y) := by
    rw [hp, hM]
    change exp (μ * y) * √(H y) + u - exp (μ * (y - x)) * √(H y) = _
    ring
  have hdiff0 : 0 ≤ deriv (Y v) x - M μ v x * √(H y) := by
    rw [hdiff]
    exact add_nonneg hu.le (mul_nonneg he0 (sqrt_nonneg _))
  have hdiff' : deriv (Y v) x - M μ v x * √(H y) ≤
      (1 + B * μ * T * Q) * u := by
    rw [hdiff]
    calc
      u + (exp (μ * y) - exp (μ * (y - x))) * √(H y)
          ≤ u + (B * μ * T * u) * Q := by
        apply add_le_add_right
        exact mul_le_mul he hh (sqrt_nonneg _) (by positivity)
      _ = (1 + B * μ * T * Q) * u := by ring
  have hsquare := pow_le_pow_left₀ hdiff0 hdiff' 2
  have hlinear : M μ v x * D y ≤ B * exp t * Q := by
    exact (mul_le_mul_of_nonneg_left hd hmp).trans
      (mul_le_mul_of_nonneg_right hm' hQ.le)
  change (deriv (Y v) x - M μ v x * √(H y)) ^ 2 / 2 +
    M μ v x * D y ≤ riseCostConst μ T B Q * exp t
  calc
    _ ≤ ((1 + B * μ * T * Q) * u) ^ 2 / 2 + B * exp t * Q :=
      add_le_add (div_le_div_of_nonneg_right hsquare (by norm_num)) hlinear
    _ = riseCostConst μ T B Q * exp t := by
      rw [mul_pow, hu2]
      unfold riseCostConst
      ring

private lemma rise_density_stay {v : ℝ → ℝ} {t B x a : ℝ}
    (hn : 0 ≤ H a) (hD : D a < 0)
    (hl : exp t ≤ M μ v x) (hu : M μ v x ≤ B * exp t)
    (hH : H (Y v x) = H a) (hd : D (Y v x) = D a)
    (hp : deriv (Y v) x = 0) :
    density μ H D v x ≤
      (B ^ 2 / 2) * (exp t ^ 2 * H a) + exp t * D a := by
  have hmp : 0 ≤ M μ v x := (exp_pos _).le
  have hsq := pow_le_pow_left₀ hmp hu 2
  have hlin := mul_le_mul_of_nonpos_right hl hD.le
  unfold density L
  rw [hp, hH, hd, zero_sub, neg_sq, mul_pow, Real.sq_sqrt hn]
  calc
    M μ v x ^ 2 * H a / 2 + M μ v x * D a
        ≤ (B * exp t) ^ 2 * H a / 2 + exp t * D a :=
      add_le_add
        (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hsq hn)
          (by norm_num)) hlin
    _ = (B ^ 2 / 2) * (exp t ^ 2 * H a) + exp t * D a := by ring

private lemma rise_integral_le {f : ℝ → ℝ} {a b B : ℝ}
    (hab : a ≤ b) (hi : IntervalIntegrable f volume a b)
    (hb : ∀ x ∈ Ioo a b, f x ≤ B) :
    (∫ x in a..b, f x) ≤ (b - a) * B := by
  have hc : IntervalIntegrable (fun _ : ℝ => B) volume a b :=
    continuous_const.intervalIntegrable _ _
  have hne : ∀ᵐ x : ℝ ∂volume, x ≠ b := by
    simp [ae_iff]
  have hne' : ∀ᵐ x : ℝ ∂volume.restrict (Ioc a b), x ≠ b :=
    ae_restrict_of_ae hne
  have hcomp : ∀ᵐ x : ℝ ∂volume.restrict (Ioc a b), f x ≤ B := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc, hne'] with x hx hxb
    exact hb x ⟨hx.1, lt_of_le_of_ne hx.2 hxb⟩
  have h : (∫ x in a..b, f x) ≤ ∫ _ in a..b, B := by
    rw [intervalIntegral.integral_of_le hab, intervalIntegral.integral_of_le hab]
    exact integral_mono_ae hi.1 hc.1 hcomp
  simpa only [intervalIntegral.integral_const, smul_eq_mul] using h

private lemma rise_integrable_subinterval {f : ℝ → ℝ} {a b : ℝ}
    (hi : IntervalIntegrable f volume 0 T)
    (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ T) :
    IntervalIntegrable f volume a b := by
  constructor
  · exact hi.1.mono_set (Ioc_subset_Ioc ha hb)
  · rw [Ioc_eq_empty (not_lt.mpr hab)]
    simp

private lemma rise_action_bound {v : ℝ → ℝ} {t s A B C a : ℝ}
    (hs : Shape μ T H) (hd : Corners T H D) (hv : Loop T v)
    (hA : 0 < A) (hs0 : 0 ≤ s) (hs2 : s ≤ T / 2)
    (hst : s * exp t ≤ C * size N t) (ha : D a < 0)
    (hfast : ∀ x ∈ Ioo 0 s, density μ H D v x ≤ A * exp t)
    (hstay : ∀ x ∈ Ioo s T, density μ H D v x ≤
      B ^ 2 / 2 * (exp t ^ 2 * H a) + exp t * D a) :
    action μ T H D v ≤
      A * C * size N t + (T * (B ^ 2 / 2)) * (exp t ^ 2 * H a) +
        (T / 2) * exp t * D a := by
  have hT := hs.period_pos
  have hsT : s ≤ T := by linarith
  have hi : IntervalIntegrable (density μ H D v) volume 0 T :=
    action_integrable hv hs.cont hd.continuous
  have hil := rise_integrable_subinterval hi le_rfl hs0 hsT
  have hir := rise_integrable_subinterval hi hs0 hsT le_rfl
  have hl := rise_integral_le hs0 hil hfast
  have hr := rise_integral_le hsT hir hstay
  have hH := hs.nonneg a
  have hp : 0 ≤ B ^ 2 / 2 * (exp t ^ 2 * H a) := by positivity
  have hn : exp t * D a ≤ 0 :=
    (mul_neg_of_pos_of_neg (exp_pos _) ha).le
  have h1 : s * (A * exp t) ≤ A * C * size N t := by
    calc
      s * (A * exp t) = A * (s * exp t) := by ring
      _ ≤ A * (C * size N t) := mul_le_mul_of_nonneg_left hst hA.le
      _ = A * C * size N t := by ring
  have h2 := mul_le_mul_of_nonneg_right (sub_le_self T hs0) hp
  have h3 := mul_le_mul_of_nonpos_right (show T / 2 ≤ T - s by linarith) hn
  unfold action
  rw [← intervalIntegral.integral_add_adjacent_intervals hil hir]
  linarith

private lemma rise_uniform_bounds (hs : Shape μ T H) (hd : Corners T H D) :
    ∃ Q : ℝ, 0 < Q ∧ (∀ y, √(H y) ≤ Q) ∧ (∀ y, D y ≤ Q) := by
  have hp : Function.Periodic (fun y => √(H y)) T := by
    intro y
    simp only [hs.periodic y]
  obtain ⟨x, hx⟩ := periodic_max hs.period_pos hp
    (Real.continuous_sqrt.comp hs.cont)
  obtain ⟨z, hz⟩ := periodic_max hs.period_pos hd.periodic hd.continuous
  refine ⟨1 + max (√(H x)) (D z), ?_, ?_, ?_⟩
  · have h := le_max_left (√(H x)) (D z)
    linarith [sqrt_nonneg (H x)]
  · intro y
    exact (hx y).trans ((le_max_left _ _).trans (by linarith))
  · intro y
    exact (hz y).trans ((le_max_right _ _).trans (by linarith))

private lemma rise_competitor (hs : Shape μ T H) (hd : Corners T H D)
    {Q C t a : ℝ} (hQ : 0 < Q)
    (hroot : ∀ y, √(H y) ≤ Q) (hD : ∀ y, D y ≤ Q)
    (ht : 2 ≤ t) (ha : D a < 0)
    (hpass : ∀ b : ℝ, (∫ y in b..b + T, riseWeight H t y) ≤ C * size N t) :
    let B := exp (2 * μ * T)
    let A := riseCostConst μ T B Q
    ∃ v, Loop T v ∧ action μ T H D v ≤
      A * C * size N t + (T * (B ^ 2 / 2)) * (exp t ^ 2 * H a) +
        (T / 2) * exp t * D a := by
  let B := exp (2 * μ * T)
  let A := riseCostConst μ T B Q
  have hB : 0 < B := exp_pos _
  have hm := hs.mu_pos
  have hT := hs.period_pos
  have hA : 0 < A := by
    dsimp only [A, riseCostConst]
    positivity
  obtain ⟨b, hbH, hbD, hb, hb'⟩ := rise_residue hs hd t a
  let f := riseSpeed μ H t
  let s := riseClock f b (b + T)
  have htime : 0 < s ∧ s ≤ T / 2 ∧ s * exp (t / 2) ≤ T ∧
      s * exp t ≤ C * size N t := rise_time_bounds hs ht hb (hpass b)
  obtain ⟨hs0, hs2, hsu, hst⟩ := htime
  have hsT : s ≤ T := by linarith
  obtain ⟨v, hv, hfast, hstay⟩ := rise_arc hT
    (riseSpeed_cont hs.cont μ t) (riseSpeed_pos μ H t) b hsT
  refine ⟨v, hv, ?_⟩
  apply rise_action_bound (B := B) hs hd hv hA hs0.le hs2 hst ha
  · intro x hx
    obtain ⟨hy, hp⟩ := hfast x hx
    have hxt : x * exp (t / 2) ≤ T :=
      (mul_le_mul_of_nonneg_right hx.2.le (exp_pos _).le).trans hsu
    have hy' : exp (μ * Y v x) ≤ B * exp t := by
      exact (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hy.2 hm.le)).trans hb'
    exact rise_density_fast hm hT hB hQ hx.1.le hxt hy'
      (hroot _) (hD _) hp
  · intro x hx
    obtain ⟨hy, hp⟩ := hstay x hx
    have hx0 : 0 ≤ x := hs0.le.trans hx.1.le
    have hxT : x ≤ T := hx.2.le
    have hvx : v x = b + T - x := by
      unfold Y at hy
      linarith
    have hl : exp t ≤ M μ v x := by
      unfold M
      rw [hvx]
      exact hb.trans (Real.exp_le_exp.mpr
        (mul_le_mul_of_nonneg_left (by linarith) hm.le))
    have hu : M μ v x ≤ B * exp t := by
      unfold M
      rw [hvx]
      exact (Real.exp_le_exp.mpr
        (mul_le_mul_of_nonneg_left (sub_le_self _ hx0) hm.le)).trans hb'
    exact rise_density_stay (hs.nonneg a) ha hl hu
      (by rw [hy, hbH]) (by rw [hy, hbD]) hp

theorem proveRiseGap : RiseGap := by
  intro μ T H D N hs hm hd
  obtain ⟨Q, hQ, hroot, hD⟩ := rise_uniform_bounds hs hd
  obtain ⟨C, hC, hpass⟩ := rise_passage hs hm
  let B := exp (2 * μ * T)
  let A := riseCostConst μ T B Q
  let K := A * C + T * (B ^ 2 / 2)
  have hT := hs.period_pos
  have hμ := hs.mu_pos
  have hB : 0 < B := exp_pos _
  have hA : 0 < A := by
    dsimp only [A, riseCostConst]
    positivity
  have hK : 0 < K := by
    dsimp only [K]
    positivity
  refine ⟨K, T / 2, hK, half_pos hT, ?_⟩
  filter_upwards [eventually_ge_atTop (2 : ℝ)] with t ht
  intro a ha
  obtain ⟨v, hv, hcost⟩ :=
    rise_competitor hs hd hQ hroot hD ht ha (hpass t ht)
  refine ⟨v, hv, hcost.trans ?_⟩
  have hsize : 0 ≤ size N t := rise_size_nonneg ht
  have hH := hs.nonneg a
  have h1 : 0 ≤ A * C * (exp t ^ 2 * H a) := by positivity
  have h2 : 0 ≤ T * (B ^ 2 / 2) * size N t := by positivity
  change A * C * size N t + T * (B ^ 2 / 2) * (exp t ^ 2 * H a) +
      T / 2 * exp t * D a ≤
    K * (exp t ^ 2 * H a + size N t) + T / 2 * exp t * D a
  dsimp only [K]
  linarith

end PrimePeriod.Rigidity
