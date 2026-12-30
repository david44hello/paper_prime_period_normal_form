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

private def strictWeight (H D : ℝ → ℝ) (k t : ℝ) (y : ℝ) : ℝ :=
  k * min (plusPart D y) 1 / (√(H y) + exp (-(t / 2)))

private lemma strictWeight_continuous {H D : ℝ → ℝ} (hH : Continuous H)
    (hD : Continuous D) (k t : ℝ) :
    Continuous (strictWeight H D k t) := by
  unfold strictWeight plusPart
  exact (continuous_const.mul ((hD.max continuous_const).min continuous_const)).div
    (hH.sqrt.add continuous_const)
    (fun y => (add_pos_of_nonneg_of_pos (sqrt_nonneg _) (exp_pos _)).ne')

private lemma strictWeight_periodic {H D : ℝ → ℝ} {T : ℝ}
    (hH : Function.Periodic H T) (hD : Function.Periodic D T) (k t : ℝ) :
    Function.Periodic (strictWeight H D k t) T := by
  intro y
  unfold strictWeight plusPart
  rw [hH y, hD y]

private lemma strictWeight_nonneg (H D : ℝ → ℝ) {k : ℝ} (hk : 0 < k)
    (t y : ℝ) : 0 ≤ strictWeight H D k t y := by
  have hd : 0 ≤ plusPart D y := le_max_right _ _
  exact div_nonneg
    (mul_nonneg hk.le (le_min hd zero_le_one))
    (add_nonneg (sqrt_nonneg _) (exp_pos _).le)

private lemma strict_square_estimate {p m h d g e k η : ℝ}
    (hm : 0 ≤ m) (hh : 0 ≤ h) (hd : 0 ≤ d) (hg : 0 ≤ g)
    (he : 0 < e) (hk : 0 ≤ k) (hk₁ : k ≤ 1 / 2)
    (hkη : k ≤ η) (hηm : η ≤ m * e ^ 2)
    (heq : g * (h + e) = k * min d 1) :
    g * |p| ≤ L p m h d := by
  have hmin : 0 ≤ min d 1 := le_min hd zero_le_one
  have hsmall : g * (h + e) ≤ d / 2 := by
    rw [heq]
    calc
      k * min d 1 ≤ (1 / 2 : ℝ) * d :=
        mul_le_mul hk₁ (min_le_left _ _) hmin (by norm_num)
      _ = d / 2 := by ring
  have hlarge : g * (h + e) ≤ η := by
    rw [heq]
    exact (mul_le_of_le_one_right hk (min_le_right _ _)).trans hkη
  have hgh : g * h ≤ d / 2 :=
    (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right he.le) hg).trans hsmall
  have hge : g * e ≤ g * (h + e) :=
    mul_le_mul_of_nonneg_left (le_add_of_nonneg_left hh) hg
  have hge₁ : g * e ≤ m * e ^ 2 := hge.trans (hlarge.trans hηm)
  have hge₂ : g * e ≤ d := by linarith
  have hg₂ : g ^ 2 ≤ m * d := by
    apply le_of_mul_le_mul_right _ (pow_pos he 2)
    calc
      g ^ 2 * e ^ 2 = (g * e) * (g * e) := by ring
      _ ≤ (m * e ^ 2) * d :=
        mul_le_mul hge₁ hge₂ (mul_nonneg hg he.le)
          (mul_nonneg hm (sq_nonneg _))
      _ = m * d * e ^ 2 := by ring
  have htri : |p| ≤ |p - m * h| + m * h := by
    simpa only [sub_add_cancel, abs_of_nonneg (mul_nonneg hm hh)] using
      abs_add_le (p - m * h) (m * h)
  have hyoung : g * |p - m * h| ≤ (p - m * h) ^ 2 / 2 + g ^ 2 / 2 := by
    nlinarith only [sq_nonneg (|p - m * h| - g), sq_abs (p - m * h)]
  calc
    g * |p| ≤ g * (|p - m * h| + m * h) :=
      mul_le_mul_of_nonneg_left htri hg
    _ ≤ L p m h d := by
      unfold L
      nlinarith only [hyoung, hg₂, mul_le_mul_of_nonneg_left hgh hm]

private lemma strictWeight_cost (H D : ℝ → ℝ) {k η t m : ℝ}
    (hk : 0 < k) (hk₁ : k ≤ 1 / 2) (hkη : k ≤ η) (hη : 0 < η)
    (hm : η * exp t ≤ m) (y p : ℝ) :
    strictWeight H D k t y * |p| ≤ L p m (√(H y)) (plusPart D y) := by
  have hscale : exp t * exp (-(t / 2)) ^ 2 = 1 := by
    rw [sq, ← Real.exp_add, ← Real.exp_add]
    rw [show t + (-(t / 2) + -(t / 2)) = 0 by ring, Real.exp_zero]
  have hηm : η ≤ m * exp (-(t / 2)) ^ 2 := by
    calc
      η = η * exp t * exp (-(t / 2)) ^ 2 := by
        rw [mul_assoc, hscale, mul_one]
      _ ≤ m * exp (-(t / 2)) ^ 2 :=
        mul_le_mul_of_nonneg_right hm (sq_nonneg _)
  have hm₀ : 0 ≤ m := (mul_pos hη (exp_pos _)).le.trans hm
  refine strict_square_estimate hm₀ (sqrt_nonneg _) (le_max_right _ _)
    (strictWeight_nonneg H D hk t y) (exp_pos _) hk.le hk₁ hkη hηm ?_
  unfold strictWeight
  exact div_mul_cancel₀ _ (add_pos_of_nonneg_of_pos (sqrt_nonneg _) (exp_pos _)).ne'

private lemma strict_integral_extend {f : ℝ → ℝ} (hf : Continuous f)
    (hf₀ : ∀ x, 0 ≤ f x) {a b c : ℝ} (hbc : b ≤ c) :
    (∫ x in a..b, f x) ≤ ∫ x in a..c, f x := by
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (hf.intervalIntegrable a b) (hf.intervalIntegrable b c)]
  exact le_add_of_nonneg_right
    (intervalIntegral.integral_nonneg hbc (fun x _ => hf₀ x))

private lemma strict_winding {T : ℝ} {v f q : ℝ → ℝ}
    (hT : 0 < T) (hv : Loop T v) (hf : Continuous f)
    (hf₀ : ∀ x, 0 ≤ f x) (hp : Function.Periodic f T)
    (hq : IntervalIntegrable q volume 0 T)
    (hdom : ∀ x ∈ Icc 0 T, f (Y v x) * |deriv (Y v) x| ≤ q x)
    (a : ℝ) :
    (∫ y in a..a + T, f y) ≤ ∫ x in (0 : ℝ)..T, q x := by
  let F : ℝ → ℝ := fun y => ∫ z in (0 : ℝ)..y, f z
  have hF (y : ℝ) : HasDerivAt F (f y) y := by
    exact intervalIntegral.integral_hasDerivAt_right
      (hf.intervalIntegrable 0 y)
      hf.stronglyMeasurable.stronglyMeasurableAtFilter hf.continuousAt
  have hdiff (y z : ℝ) : (∫ x in y..z, f x) = F z - F y := by
    exact intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun x _ => hF x) (hf.intervalIntegrable y z)
  obtain ⟨b, hb⟩ := periodic_max hT hp hf
  let C : ℝ≥0 := ⟨f b, hf₀ b⟩
  have hFL : LipschitzWith C F := by
    refine LipschitzWith.of_dist_le_mul fun x y => ?_
    rw [dist_eq_norm, Real.dist_eq, ← hdiff y x]
    apply intervalIntegral.norm_integral_le_of_norm_le_const
    intro z _
    rw [Real.norm_eq_abs, abs_of_nonneg (hf₀ z)]
    exact hb z
  obtain ⟨K, hY⟩ := lipY hv
  let G : ℝ → ℝ := F ∘ Y v
  have hGL : LipschitzWith (C * K) G := hFL.comp hY
  have hG : AbsolutelyContinuousOnInterval G 0 T := by
    first
    | exact hGL.lipschitzOnWith.absolutelyContinuousOnInterval
    | exact hGL.absolutelyContinuousOnInterval
    | exact hGL.absolutelyContinuousOnInterval 0 T
  have hshift (y : ℝ) :
      HasDerivAt (fun z => F (z + T) - F z) 0 y := by
    have h := ((hF (y + T)).comp y
      ((hasDerivAt_id' y).add_const T)).sub (hF y)
    simp only [Function.comp_def, hp y, mul_one, sub_self] at h
    exact h
  have hperiod : F (Y v 0 + T) - F (Y v 0) = F (a + T) - F a := by
    have hz : (∫ _x in a..Y v 0, (0 : ℝ)) =
        (F (Y v 0 + T) - F (Y v 0)) - (F (a + T) - F a) := by
      exact intervalIntegral.integral_eq_sub_of_hasDerivAt
        (f := fun z => F (z + T) - F z)
        (fun x _ => hshift x) (continuous_const.intervalIntegrable _ _)
    apply sub_eq_zero.mp
    exact hz.symm.trans (by simp)
  have hYT : Y v T = Y v 0 + T := by
    have h := hv.1 0
    rw [zero_add] at h
    unfold Y
    rw [h]
    ring
  have hFTC : (∫ x in (0 : ℝ)..T, deriv G x) = F (Y v T) - F (Y v 0) :=
    hG.integral_deriv_eq_sub
  have hae : ∀ᵐ x ∂(volume : Measure ℝ), DifferentiableAt ℝ (Y v) x := by
    first
    | exact hY.ae_differentiableAt volume
    | exact hY.ae_differentiableAt
  calc
    (∫ y in a..a + T, f y) = F (a + T) - F a := hdiff _ _
    _ = F (Y v T) - F (Y v 0) := by rw [hYT, hperiod]
    _ = ∫ x in (0 : ℝ)..T, deriv G x := hFTC.symm
    _ ≤ ∫ x in (0 : ℝ)..T, q x := by
      rw [intervalIntegral.integral_of_le hT.le,
        intervalIntegral.integral_of_le hT.le]
      by_cases hi : IntegrableOn (deriv G) (Ioc 0 T) volume
      · refine MeasureTheory.integral_mono_ae hi hq.1 ?_
        filter_upwards [ae_restrict_of_ae hae,
          ae_restrict_mem measurableSet_Ioc] with x hx hxt
        have hchain : deriv G x = f (Y v x) * deriv (Y v) x :=
          ((hF (Y v x)).comp x hx.hasDerivAt).deriv
        rw [hchain]
        exact (mul_le_mul_of_nonneg_left (le_abs_self _) (hf₀ _)).trans
          (hdom x ⟨hxt.1.le, hxt.2⟩)
      · rw [MeasureTheory.integral_undef hi]
        apply MeasureTheory.integral_nonneg_of_ae
        filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hxt
        exact (mul_nonneg (hf₀ _) (abs_nonneg _)).trans
          (hdom x ⟨hxt.1.le, hxt.2⟩)

private lemma strict_root_bound {μ T a : ℝ} {H D : ℝ → ℝ} {N : ℕ}
    (hs : Shape μ T H) (hd : Offset T H D) (ha : AtIndex H a N)
    (hDa : 0 < D a) :
    ∃ r K δ : ℝ, 0 < r ∧ r ≤ T ∧ 1 ≤ K ∧ 0 < δ ∧
      ∀ y ∈ Icc a (a + r),
        δ ≤ min (plusPart D y) 1 ∧ √(H y) ≤ K * (y - a) ^ N := by
  have hfac : ∃ g : ℝ → ℝ, AnalyticAt ℝ g a ∧ g a ≠ 0 ∧
      ∀ᶠ y in 𝓝 a, H y = (y - a) ^ (2 * N) • g y := by
    first
    | exact ((hs.analytic a).analyticOrderAt_eq_natCast).mp ha.2
    | exact (analyticOrderAt_eq_natCast (hs.analytic a)).mp ha.2
    | exact analyticOrderAt_eq_natCast.mp ha.2
  obtain ⟨g, hg, _, hfg⟩ := hfac
  let K := |g a| + 2
  have hK : 1 ≤ K := by
    unfold K
    linarith [abs_nonneg (g a)]
  have hgK : g a < K := by
    unfold K
    linarith [le_abs_self (g a)]
  have hDnear : ∀ᶠ y in 𝓝 a, D a / 2 < D y :=
    hd.continuous.continuousAt.eventually
      (Ioi_mem_nhds (by linarith : D a / 2 < D a))
  have hGnear : ∀ᶠ y in 𝓝 a, g y < K :=
    hg.continuousAt.eventually (Iio_mem_nhds hgK)
  have hnear : {y : ℝ | D a / 2 < D y ∧ g y < K ∧
      H y = (y - a) ^ (2 * N) • g y} ∈ 𝓝 a :=
    hDnear.and (hGnear.and hfg)
  obtain ⟨ρ, hρ, hball⟩ := Metric.mem_nhds_iff.mp hnear
  refine ⟨min T (ρ / 2), K, min (D a / 2) 1,
    lt_min hs.period_pos (by positivity), min_le_left _ _, hK,
    lt_min (by positivity) zero_lt_one, ?_⟩
  intro y hy
  have hya : 0 ≤ y - a := sub_nonneg.mpr hy.1
  have hyball : y ∈ Metric.ball a ρ := by
    rw [Metric.mem_ball, Real.dist_eq, abs_of_nonneg hya]
    linarith [hy.2, min_le_right T (ρ / 2)]
  obtain ⟨hdy, hgy, heq⟩ := hball hyball
  constructor
  · exact min_le_min (hdy.le.trans (le_max_left _ _)) le_rfl
  · have hK₀ : 0 ≤ K := zero_le_one.trans hK
    apply Real.sqrt_le_iff.mpr
    refine ⟨mul_nonneg hK₀ (pow_nonneg hya _), ?_⟩
    rw [heq, smul_eq_mul, Nat.mul_comm 2 N, pow_mul, mul_pow]
    rw [mul_comm (K ^ 2)]
    exact mul_le_mul_of_nonneg_left (by nlinarith [sq_nonneg (K - 1)])
      (sq_nonneg _)

private lemma strictWeight_lower {H D : ℝ → ℝ} {a K δ k t y : ℝ} {N : ℕ}
    (hK : 1 ≤ K) (hδ : 0 < δ) (hk : 0 < k) (hy : a ≤ y)
    (hd : δ ≤ min (plusPart D y) 1)
    (hh : √(H y) ≤ K * (y - a) ^ N) :
    (k * δ / K) / ((y - a) ^ N + exp (-(t / 2))) ≤
      strictWeight H D k t y := by
  have hK₀ : 0 < K := lt_of_lt_of_le zero_lt_one hK
  have hpow : 0 ≤ (y - a) ^ N := pow_nonneg (sub_nonneg.mpr hy) _
  have he := exp_pos (-(t / 2))
  have hden : √(H y) + exp (-(t / 2)) ≤
      K * ((y - a) ^ N + exp (-(t / 2))) := by
    nlinarith only [hh, mul_le_mul_of_nonneg_right hK he.le]
  have hp : 0 < (y - a) ^ N + exp (-(t / 2)) :=
    add_pos_of_nonneg_of_pos hpow he
  have hq : 0 < √(H y) + exp (-(t / 2)) :=
    add_pos_of_nonneg_of_pos (sqrt_nonneg _) he
  unfold strictWeight
  rw [div_le_div_iff₀ hp hq]
  calc
    k * δ / K * (√(H y) + exp (-(t / 2))) ≤
        k * δ / K * (K * ((y - a) ^ N + exp (-(t / 2)))) :=
      mul_le_mul_of_nonneg_left hden (by positivity)
    _ = k * δ * ((y - a) ^ N + exp (-(t / 2))) := by
      field_simp
    _ ≤ k * min (plusPart D y) 1 * ((y - a) ^ N + exp (-(t / 2))) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hd hk.le) hp.le

private lemma strict_mass_one (a : ℝ) {r B : ℝ} (hr : 0 < r) (hB : 0 < B) :
    ∀ᶠ t : ℝ in atTop, ∀ f : ℝ → ℝ, Continuous f →
      (∀ x ∈ Icc a (a + r),
        B / ((x - a) ^ (1 : ℕ) + exp (-(t / 2))) ≤ f x) →
      B / 4 * size 1 t ≤ ∫ x in a..a + r, f x := by
  filter_upwards [eventually_ge_atTop (-4 * log r)] with t ht
  intro f hf hlower
  let e := exp (-(t / 2))
  have he : 0 < e := exp_pos _
  have har : a ≤ a + r := le_add_of_nonneg_right hr.le
  have hpos (x : ℝ) (hx : x ∈ Icc a (a + r)) : 0 < x - a + e :=
    add_pos_of_nonneg_of_pos (sub_nonneg.mpr hx.1) he
  let F : ℝ → ℝ := fun x => B * log (x - a + e)
  have hder (x : ℝ) (hx : x ∈ uIcc a (a + r)) :
      HasDerivAt F (B / (x - a + e)) x := by
    rw [uIcc_of_le har] at hx
    have h := (((hasDerivAt_id' x).sub_const a).add_const e).log (hpos x hx).ne'
    simpa [F, div_eq_mul_inv] using h.const_mul B
  have hi : IntervalIntegrable (fun x => B / (x - a + e)) volume a (a + r) := by
    apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le har]
    exact continuousOn_const.div
      ((continuous_id.sub continuous_const).add continuous_const).continuousOn
      (fun x hx => (hpos x hx).ne')
  have hlog : log r ≤ log (r + e) :=
    Real.log_le_log hr (le_add_of_nonneg_right he.le)
  have heval : log e = -(t / 2) := Real.log_exp _
  have hlin : t / 4 ≤ log (r + e) - log e := by
    rw [heval]
    linarith
  calc
    B / 4 * size 1 t ≤ F (a + r) - F a := by
      rw [size, if_pos rfl]
      simp only [F, add_sub_cancel_left, sub_self, zero_add]
      nlinarith only [mul_le_mul_of_nonneg_left hlin hB.le]
    _ = ∫ x in a..a + r, B / (x - a + e) :=
      (intervalIntegral.integral_eq_sub_of_hasDerivAt hder hi).symm
    _ ≤ ∫ x in a..a + r, f x := by
      apply intervalIntegral.integral_mono_on har hi (hf.intervalIntegrable _ _)
      intro x hx
      simpa only [pow_one, e] using hlower x hx

private lemma strict_mass_large (a : ℝ) {r B : ℝ} {N : ℕ}
    (hN : 0 < N) (hne : N ≠ 1) (hr : 0 < r) (hB : 0 < B) :
    ∀ᶠ t : ℝ in atTop, ∀ f : ℝ → ℝ, Continuous f → (∀ x, 0 ≤ f x) →
      (∀ x ∈ Icc a (a + r),
        B / ((x - a) ^ N + exp (-(t / 2))) ≤ f x) →
      B / 2 * size N t ≤ ∫ x in a..a + r, f x := by
  have hN' : 0 < (N : ℝ) := by exact_mod_cast hN
  filter_upwards [eventually_ge_atTop (-(log r) * (2 * (N : ℝ)))] with t ht
  intro f hf hf₀ hlower
  let e := exp (-(t / 2))
  let u := exp (-(t / (2 * (N : ℝ))))
  have he : 0 < e := exp_pos _
  have hu : 0 < u := exp_pos _
  have hur : u ≤ r := by
    have ht' : -(log r) ≤ t / (2 * (N : ℝ)) :=
      (le_div_iff₀ (by positivity : 0 < 2 * (N : ℝ))).mpr ht
    calc
      u ≤ exp (log r) := by
        apply Real.exp_le_exp.mpr
        linarith
      _ = r := Real.exp_log hr
  have huN : u ^ N = e := by
    dsimp [u, e]
    rw [← Real.exp_nat_mul]
    congr 1
    field_simp <;> ring
  have hue : u = exp (rate N * t) * e := by
    dsimp [u, e, rate]
    rw [← Real.exp_add]
    congr 1
    field_simp <;> ring
  have hau : a ≤ a + u := le_add_of_nonneg_right hu.le
  calc
    B / 2 * size N t = ∫ _x in a..a + u, B / (e + e) := by
      rw [size, if_neg hne, intervalIntegral.integral_const, smul_eq_mul,
        add_sub_cancel_left, hue]
      field_simp <;> ring
    _ ≤ ∫ x in a..a + u, f x := by
      apply intervalIntegral.integral_mono_on hau
        (continuous_const.intervalIntegrable _ _) (hf.intervalIntegrable _ _)
      intro x hx
      have hxa : 0 ≤ x - a := sub_nonneg.mpr hx.1
      have hxu : x - a ≤ u := by linarith [hx.2]
      have hxN : (x - a) ^ N ≤ e := by
        rw [← huN]
        exact pow_le_pow_left₀ hxa hxu N
      have hxr : x ∈ Icc a (a + r) :=
        ⟨hx.1, hx.2.trans (add_le_add_right hur _)⟩
      refine le_trans ?_ (hlower x hxr)
      change B / (e + e) ≤ B / ((x - a) ^ N + e)
      exact div_le_div_of_nonneg_left hB.le
        (add_pos_of_nonneg_of_pos (pow_nonneg hxa N) he)
        (add_le_add_left hxN e)
    _ ≤ ∫ x in a..a + r, f x :=
      strict_integral_extend hf hf₀ (by linarith)

private lemma strict_mass (a : ℝ) {r B : ℝ} {N : ℕ}
    (hN : 0 < N) (hr : 0 < r) (hB : 0 < B) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ t : ℝ in atTop, ∀ f : ℝ → ℝ,
      Continuous f → (∀ x, 0 ≤ f x) →
      (∀ x ∈ Icc a (a + r),
        B / ((x - a) ^ N + exp (-(t / 2))) ≤ f x) →
      c * size N t ≤ ∫ x in a..a + r, f x := by
  by_cases hone : N = 1
  · subst N
    refine ⟨B / 4, by positivity, ?_⟩
    filter_upwards [strict_mass_one a hr hB] with t ht
    intro f hf _ hlower
    exact ht f hf hlower
  · exact ⟨B / 2, by positivity, strict_mass_large a hN hone hr hB⟩

theorem proveStrictGap : StrictGap := by
  intro μ T H D N hs hm hd hstrict
  obtain ⟨a, ha, hDa⟩ := hstrict
  obtain ⟨r, K, δ, hr, hrT, hK, hδ, hlocal⟩ :=
    strict_root_bound hs hd ha hDa
  intro η hη
  let k := min η (1 / 2 : ℝ)
  have hk : 0 < k := lt_min hη (by norm_num)
  have hk₁ : k ≤ 1 / 2 := min_le_right _ _
  have hkη : k ≤ η := min_le_left _ _
  have hK₀ : 0 < K := lt_of_lt_of_le zero_lt_one hK
  have hB : 0 < k * δ / K := div_pos (mul_pos hk hδ) hK₀
  obtain ⟨c, hc, hmass⟩ := strict_mass a hm.positive hr hB
  refine ⟨c, hc, ?_⟩
  filter_upwards [hmass] with t ht
  intro v hv hM
  let f := strictWeight H D k t
  have hf : Continuous f := strictWeight_continuous hs.cont hd.continuous k t
  have hf₀ : ∀ y, 0 ≤ f y := strictWeight_nonneg H D hk t
  have hp : Function.Periodic f T :=
    strictWeight_periodic hs.periodic hd.periodic k t
  have hlower : ∀ y ∈ Icc a (a + r),
      (k * δ / K) / ((y - a) ^ N + exp (-(t / 2))) ≤ f y := by
    intro y hy
    obtain ⟨hdy, hhy⟩ := hlocal y hy
    exact strictWeight_lower hK hδ hk hy.1 hdy hhy
  have hplus : Continuous (plusPart D) :=
    hd.continuous.max continuous_const
  have hi : IntervalIntegrable (density μ H (plusPart D) v) volume 0 T :=
    action_integrable hv hs.cont hplus
  have hdom : ∀ x ∈ Icc 0 T,
      f (Y v x) * |deriv (Y v) x| ≤ density μ H (plusPart D) v x := by
    intro x hx
    exact strictWeight_cost H D hk hk₁ hkη hη (hM x hx).1
      (Y v x) (deriv (Y v) x)
  calc
    c * size N t ≤ ∫ y in a..a + r, f y := ht f hf hf₀ hlower
    _ ≤ ∫ y in a..a + T, f y :=
      strict_integral_extend hf hf₀ (by linarith)
    _ ≤ action μ T H (plusPart D) v :=
      strict_winding hs.period_pos hv hf hf₀ hp hi hdom a

end PrimePeriod.Rigidity
