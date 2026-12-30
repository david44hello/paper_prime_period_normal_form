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

variable {μ T : ℝ} {H D f : ℝ → ℝ} {N d j n : ℕ}
  {a σ K L y : ℝ}

private def sideRay (a σ s : ℝ) : ℝ :=
  a + σ * exp (-s)

private lemma sideRay_tendsto (a σ : ℝ) :
    Tendsto (sideRay a σ) atTop (𝓝 a) := by
  have he : Tendsto (fun s : ℝ => exp (-s)) atTop (𝓝 0) :=
    Real.tendsto_exp_atBot.comp tendsto_neg_atTop_atBot
  have ha : Tendsto (fun _ : ℝ => a) atTop (𝓝 a) :=
    tendsto_const_nhds
  have hσ : Tendsto (fun _ : ℝ => σ) atTop (𝓝 σ) :=
    tendsto_const_nhds
  change Tendsto (fun s : ℝ => a + σ * exp (-s)) atTop (𝓝 a)
  simpa only [mul_zero, add_zero] using ha.add (hσ.mul he)

private lemma side_factor (hf : AnalyticAt ℝ f a)
    (hn : analyticOrderAt f a = (n : ℕ∞)) :
    ∃ g : ℝ → ℝ, AnalyticAt ℝ g a ∧ g a ≠ 0 ∧
      ∀ᶠ x in 𝓝 a, f x = (x - a) ^ n • g x := by
  first
  | exact hf.analyticOrderAt_eq_natCast.mp hn
  | exact (hf.analyticOrderAt_eq_natCast n).mp hn
  | exact (analyticOrderAt_eq_natCast hf).mp hn
  | exact analyticOrderAt_eq_natCast.mp hn

private lemma side_order_top (hf : AnalyticAt ℝ f a)
    (hn : analyticOrderAt f a = ⊤) :
    ∀ᶠ x in 𝓝 a, f x = 0 := by
  first
  | exact hf.analyticOrderAt_eq_top.mp hn
  | exact analyticOrderAt_eq_top.mp hn
  | exact (analyticOrderAt_eq_top hf).mp hn

private lemma side_ray_factor (hf : AnalyticAt ℝ f a)
    (hn : analyticOrderAt f a = (n : ℕ∞)) (hσ : σ ≠ 0) :
    ∃ (u : ℝ → ℝ) (b : ℝ), b ≠ 0 ∧ Tendsto u atTop (𝓝 b) ∧
      ∀ᶠ s : ℝ in atTop,
        f (sideRay a σ s) = exp (-(n : ℝ) * s) * u s := by
  obtain ⟨g, hg, hga, hfg⟩ := side_factor hf hn
  have ht : Tendsto (fun s => g (sideRay a σ s)) atTop (𝓝 (g a)) :=
    hg.continuousAt.tendsto.comp (sideRay_tendsto a σ)
  have hc : Tendsto (fun _ : ℝ => σ ^ n) atTop (𝓝 (σ ^ n)) :=
    tendsto_const_nhds
  refine ⟨fun s => σ ^ n * g (sideRay a σ s), σ ^ n * g a,
    mul_ne_zero (pow_ne_zero _ hσ) hga, hc.mul ht, ?_⟩
  filter_upwards [(sideRay_tendsto a σ).eventually hfg] with s hs
  change f (sideRay a σ s) = (sideRay a σ s - a) ^ n •
    g (sideRay a σ s) at hs
  have hr : sideRay a σ s - a = σ * exp (-s) := by
    unfold sideRay
    ring
  rw [hs, smul_eq_mul, hr, mul_pow,
    show -(n : ℝ) * s = (n : ℝ) * (-s) by ring, Real.exp_nat_mul]
  ring

private lemma side_profile_ray (hs : Shape μ T H)
    (ha : AtIndex H a d) (hσ : σ ≠ 0) :
    ∃ A B : ℝ, 0 < A ∧ 0 < B ∧
      ∀ᶠ s : ℝ in atTop,
        H (sideRay a σ s) ≤ A * exp (-2*d*s) ∧
        exp (-(d : ℝ)*s) ≤ B * Real.sqrt (H (sideRay a σ s)) := by
  obtain ⟨u, b, hb, hu, he⟩ :=
    side_ray_factor (hs.analytic a) ha.2 hσ
  have hbpos : 0 < b := by
    rcases lt_or_gt_of_ne hb with hneg | hpos
    · obtain ⟨s, hse, hsu⟩ :=
        (he.and (hu.eventually (Iio_mem_nhds hneg))).exists
      change u s < 0 at hsu
      have hh := hs.nonneg (sideRay a σ s)
      rw [hse] at hh
      exact False.elim ((not_lt_of_ge hh)
        (mul_neg_of_pos_of_neg (exp_pos _) hsu))
    · exact hpos
  have hb2 : 0 < b / 2 := by linarith
  have hroot : 0 < Real.sqrt (b / 2) := Real.sqrt_pos.mpr hb2
  refine ⟨2*b, (Real.sqrt (b/2))⁻¹, by positivity, inv_pos.mpr hroot, ?_⟩
  have hnear : ∀ᶠ s in atTop, u s ∈ Ioo (b/2) (2*b) :=
    hu.eventually (Ioo_mem_nhds (by linarith) (by linarith))
  filter_upwards [he, hnear] with s hse hsu
  change b / 2 < u s ∧ u s < 2*b at hsu
  have hex : -((2*d : ℕ) : ℝ) * s = -2*d*s := by
    push_cast
    ring
  rw [hex] at hse
  have hsq : exp (-(d : ℝ)*s) ^ 2 = exp (-2*d*s) := by
    rw [sq, ← Real.exp_add]
    congr 1
    ring
  constructor
  · rw [hse, mul_comm (exp _)]
    exact mul_le_mul_of_nonneg_right hsu.2.le (exp_pos _).le
  · have hsmall :
        b / 2 * exp (-(d : ℝ)*s) ^ 2 ≤ H (sideRay a σ s) := by
      rw [hsq, hse, mul_comm (exp _)]
      exact mul_le_mul_of_nonneg_right hsu.1.le (exp_pos _).le
    have hsmall' := Real.sqrt_le_sqrt hsmall
    rw [Real.sqrt_mul hb2.le, Real.sqrt_sq (exp_pos _).le] at hsmall'
    calc
      exp (-(d : ℝ)*s) =
          (Real.sqrt (b/2))⁻¹ * (Real.sqrt (b/2) * exp (-(d : ℝ)*s)) := by
            rw [← mul_assoc, inv_mul_cancel₀ hroot.ne', one_mul]
      _ ≤ (Real.sqrt (b/2))⁻¹ * Real.sqrt (H (sideRay a σ s)) :=
        mul_le_mul_of_nonneg_left hsmall' (inv_pos.mpr hroot).le

private lemma side_offset_ray (hc : Continuous D) (ha : 0 ≤ D a)
    (hf : AnalyticAt ℝ f a) (hσ : σ ≠ 0)
    (heq : ∀ᶠ s : ℝ in atTop, D (sideRay a σ s) = f (sideRay a σ s)) :
    (∀ᶠ s : ℝ in atTop, 0 ≤ D (sideRay a σ s)) ∨
    ∃ j : ℕ, 0 < j ∧ ∃ c C : ℝ, 0 < c ∧ 0 < C ∧
      ∀ᶠ s : ℝ in atTop,
        c * exp (-(j : ℝ)*s) ≤ -D (sideRay a σ s) ∧
        -D (sideRay a σ s) ≤ C * exp (-(j : ℝ)*s) := by
  by_cases htop : analyticOrderAt f a = ⊤
  · left
    have hz := (sideRay_tendsto a σ).eventually (side_order_top hf htop)
    filter_upwards [heq, hz] with s hse hsz
    rw [hse, hsz]
  · let j := (analyticOrderAt f a).toNat
    have hjord : analyticOrderAt f a = (j : ℕ∞) :=
      (ENat.coe_toNat htop).symm
    obtain ⟨u, b, hb, hu, he⟩ := side_ray_factor hf hjord hσ
    rcases lt_or_gt_of_ne hb with hneg | hpos
    · right
      have hnear : ∀ᶠ s in atTop, u s ∈ Ioo (2*b) (b/2) :=
        hu.eventually (Ioo_mem_nhds (by linarith) (by linarith))
      have hbounds : ∀ᶠ s : ℝ in atTop,
          -(b/2) * exp (-(j : ℝ)*s) ≤ -D (sideRay a σ s) ∧
          -D (sideRay a σ s) ≤ -(2*b) * exp (-(j : ℝ)*s) := by
        filter_upwards [heq, he, hnear] with s hse hsf hsu
        change 2*b < u s ∧ u s < b/2 at hsu
        have hval : -D (sideRay a σ s) = (-u s) * exp (-(j : ℝ)*s) := by
          rw [hse, hsf]
          ring
        rw [hval]
        exact ⟨mul_le_mul_of_nonneg_right (neg_le_neg hsu.2.le) (exp_pos _).le,
          mul_le_mul_of_nonneg_right (neg_le_neg hsu.1.le) (exp_pos _).le⟩
      have hj : 0 < j := by
        by_contra hj
        have hj0 : j = 0 := by omega
        have ht : Tendsto (fun s => D (sideRay a σ s)) atTop (𝓝 (D a)) :=
          (hc.tendsto a).comp (sideRay_tendsto a σ)
        have hlim : ∀ᶠ s in atTop, b / 2 < D (sideRay a σ s) :=
          ht.eventually (Ioi_mem_nhds (show b / 2 < D a by linarith))
        obtain ⟨s, hsb, hsl⟩ := (hbounds.and hlim).exists
        have hlow := hsb.1
        simp [hj0] at hlow
        linarith
      exact ⟨j, hj, -(b/2), -(2*b), by linarith, by linarith, hbounds⟩
    · left
      have hnear : ∀ᶠ s in atTop, 0 < u s :=
        hu.eventually (Ioi_mem_nhds hpos)
      filter_upwards [heq, he, hnear] with s hse hsf hsu
      rw [hse, hsf]
      exact (mul_pos (exp_pos _) hsu).le

private def sidePoint (H D : ℝ → ℝ) (N : ℕ) (K y : ℝ) : Prop :=
  -D y ≤ K * Real.sqrt (H y) ∨
  ∃ d j : ℕ, 0 < j ∧ j < d ∧ d ≤ N ∧ Side H D d j ∧
    ∃ s : ℝ, -D y ≤ K * exp (-(j : ℝ)*s) ∧
      exp (-(d : ℝ)*s) ≤ K * Real.sqrt (H y)

private lemma sidePoint_mono (hKL : K ≤ L) (h : sidePoint H D N K y) :
    sidePoint H D N L y := by
  rcases h with h | ⟨d, j, hj, hjd, hdN, hside, s, h₁, h₂⟩
  · exact Or.inl (h.trans (mul_le_mul_of_nonneg_right hKL (Real.sqrt_nonneg _)))
  · exact Or.inr ⟨d, j, hj, hjd, hdN, hside, s,
      h₁.trans (mul_le_mul_of_nonneg_right hKL (exp_pos _).le),
      h₂.trans (mul_le_mul_of_nonneg_right hKL (Real.sqrt_nonneg _))⟩

private lemma sidePoint_nonneg (hK : 0 ≤ K) (hy : 0 ≤ D y) :
    sidePoint H D N K y :=
  Or.inl ((neg_nonpos.mpr hy).trans (mul_nonneg hK (Real.sqrt_nonneg _)))

private lemma sidePoint_ray (hs : Shape μ T H) (hd : Offset T H D)
    (ha : AtIndex H a d) (hdN : d ≤ N) (hσ : σ ≠ 0)
    (hf : AnalyticAt ℝ f a)
    (heq : ∀ᶠ s : ℝ in atTop, D (sideRay a σ s) = f (sideRay a σ s)) :
    ∃ K : ℝ, 0 < K ∧
      ∀ᶠ s : ℝ in atTop, sidePoint H D N K (sideRay a σ s) := by
  obtain ⟨A, B, hA, hB, hpow⟩ := side_profile_ray hs ha hσ
  rcases side_offset_ray hd.continuous (hd.nonneg a ha.1) hf hσ heq with
    hgood | ⟨j, hj, c, C, hc, hC, hneg⟩
  · refine ⟨1, one_pos, ?_⟩
    filter_upwards [hgood] with s hsg
    exact sidePoint_nonneg zero_le_one hsg
  · by_cases hjd : j < d
    · have hside : Side H D d j := by
        refine ⟨A, c, hA, hc, ?_⟩
        filter_upwards [hpow, hneg] with s hsp hsn
        exact ⟨sideRay a σ s, hsp.1, hsn.1⟩
      refine ⟨max C B, lt_of_lt_of_le hC (le_max_left _ _), ?_⟩
      filter_upwards [hpow, hneg] with s hsp hsn
      exact Or.inr ⟨d, j, hj, hjd, hdN, hside, s,
        hsn.2.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (exp_pos _).le),
        hsp.2.trans (mul_le_mul_of_nonneg_right (le_max_right _ _)
          (Real.sqrt_nonneg _))⟩
    · have hdj : (d : ℝ) ≤ (j : ℝ) := by
        exact_mod_cast (le_of_not_gt hjd)
      refine ⟨C * B, mul_pos hC hB, ?_⟩
      filter_upwards [hpow, hneg, eventually_ge_atTop (0 : ℝ)] with s hsp hsn hs0
      apply Or.inl
      calc
        -D (sideRay a σ s) ≤ C * exp (-(j : ℝ)*s) := hsn.2
        _ ≤ C * exp (-(d : ℝ)*s) :=
          mul_le_mul_of_nonneg_left
            (exp_le_exp.mpr (mul_le_mul_of_nonneg_right (neg_le_neg hdj) hs0)) hC.le
        _ ≤ C * (B * Real.sqrt (H (sideRay a σ s))) :=
          mul_le_mul_of_nonneg_left hsp.2 hC.le
        _ = C * B * Real.sqrt (H (sideRay a σ s)) := by ring

private lemma side_distance {r b : ℝ} (hr : 0 < r) (hb : r < exp (-b)) :
    ∃ s : ℝ, b ≤ s ∧ exp (-s) = r := by
  have he : exp (-(-log r)) = r := by rw [neg_neg, Real.exp_log hr]
  refine ⟨-log r, ?_, he⟩
  have hlt : exp (-(-log r)) < exp (-b) := by
    rw [he]
    exact hb
  have h := exp_lt_exp.mp hlt
  linarith

private lemma sidePoint_at_zero (hs : Shape μ T H) (hm : Highest H N)
    (hd : Offset T H D) (ha : H a = 0) :
    ∃ K : ℝ, 0 < K ∧ ∀ᶠ y in 𝓝 a, sidePoint H D N K y := by
  obtain ⟨d, _, hindex⟩ := hs.even ha
  have hdN : d ≤ N := by
    have hm' := hm.maximal a ha
    rw [hindex.2] at hm'
    have h2 : 2*d ≤ 2*N := by exact_mod_cast hm'
    omega
  obtain ⟨fl, hfl, hel⟩ := hd.left a ha
  obtain ⟨fr, hfr, her⟩ := hd.right a ha
  have htl : Tendsto (sideRay a (-1)) atTop (𝓝[≤] a) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨sideRay_tendsto a (-1), ?_⟩
    filter_upwards with s
    change a + (-1 : ℝ) * exp (-s) ≤ a
    linarith [exp_pos (-s)]
  have htr : Tendsto (sideRay a 1) atTop (𝓝[≥] a) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨sideRay_tendsto a 1, ?_⟩
    filter_upwards with s
    change a ≤ a + (1 : ℝ) * exp (-s)
    linarith [exp_pos (-s)]
  have hel' : ∀ᶠ s : ℝ in atTop,
      D (sideRay a (-1) s) = fl (sideRay a (-1) s) :=
    htl.eventually hel
  have her' : ∀ᶠ s : ℝ in atTop,
      D (sideRay a 1 s) = fr (sideRay a 1 s) :=
    htr.eventually her
  obtain ⟨L, hL, hleft⟩ :=
    sidePoint_ray hs hd hindex hdN (show (-1 : ℝ) ≠ 0 by norm_num) hfl hel'
  obtain ⟨R, hR, hright⟩ :=
    sidePoint_ray hs hd hindex hdN (show (1 : ℝ) ≠ 0 by norm_num) hfr her'
  obtain ⟨b, hb⟩ := eventually_atTop.1 (hleft.and hright)
  have hK : 0 < max L R := lt_of_lt_of_le hL (le_max_left _ _)
  refine ⟨max L R, hK, ?_⟩
  have hδ := exp_pos (-b)
  filter_upwards [Ioo_mem_nhds
    (show a - exp (-b) < a by linarith)
    (show a < a + exp (-b) by linarith)] with y hy
  change a - exp (-b) < y ∧ y < a + exp (-b) at hy
  rcases lt_trichotomy y a with hya | hya | hya
  · obtain ⟨s, hsb, he⟩ :=
      side_distance (sub_pos.mpr hya)
        (show a - y < exp (-b) by linarith [hy.1])
    have hval : sideRay a (-1) s = y := by
      unfold sideRay
      rw [he]
      ring
    have hpoint := (hb s hsb).1
    rw [hval] at hpoint
    exact sidePoint_mono (le_max_left _ _) hpoint
  · subst y
    exact sidePoint_nonneg hK.le (hd.nonneg a ha)
  · obtain ⟨s, hsb, he⟩ :=
      side_distance (sub_pos.mpr hya)
        (show y - a < exp (-b) by linarith [hy.2])
    have hval : sideRay a 1 s = y := by
      unfold sideRay
      rw [he]
      ring
    have hpoint := (hb s hsb).2
    rw [hval] at hpoint
    exact sidePoint_mono (le_max_right _ _) hpoint

private lemma sidePoint_local (hs : Shape μ T H) (hm : Highest H N)
    (hd : Offset T H D) (a : ℝ) :
    ∃ K : ℝ, 0 < K ∧ ∀ᶠ y in 𝓝 a, sidePoint H D N K y := by
  by_cases ha : H a = 0
  · exact sidePoint_at_zero hs hm hd ha
  · have hHa : 0 < H a := lt_of_le_of_ne (hs.nonneg a) (Ne.symm ha)
    have hroot : 0 < Real.sqrt (H a) := Real.sqrt_pos.mpr hHa
    let K := (|D a| + 1) / Real.sqrt (H a)
    have hK : 0 < K := div_pos (by positivity) hroot
    have hstrict : 0 < K * Real.sqrt (H a) + D a := by
      dsimp [K]
      rw [div_mul_cancel₀ _ hroot.ne']
      linarith [neg_le_abs (D a)]
    have hc : Continuous (fun y => K * Real.sqrt (H y) + D y) :=
      (continuous_const.mul hs.cont.sqrt).add hd.continuous
    have hnear : ∀ᶠ y in 𝓝 a, 0 < K * Real.sqrt (H y) + D y :=
      (hc.tendsto a).eventually (Ioi_mem_nhds hstrict)
    refine ⟨K, hK, ?_⟩
    filter_upwards [hnear] with y hy
    exact Or.inl (by linarith)

private lemma side_compact_bound (P : ℝ → ℝ → Prop) (T : ℝ)
    (hmono : ∀ k l x : ℝ, k ≤ l → P k x → P l x)
    (hloc : ∀ a : ℝ, ∃ K : ℝ, 0 < K ∧ ∀ᶠ y in 𝓝 a, P K y) :
    ∃ K : ℝ, 0 < K ∧ ∀ y ∈ Icc (0 : ℝ) T, P K y := by
  by_contra! h
  have hbad : ∀ n : ℕ, ∃ y ∈ Icc (0 : ℝ) T, ¬ P ((n : ℝ) + 1) y := by
    intro n
    exact h ((n : ℝ) + 1) (by positivity)
  choose x hx hfail using hbad
  obtain ⟨a, _, φ, hφ, hlim⟩ := isCompact_Icc.tendsto_subseq hx
  obtain ⟨K, _, hK⟩ := hloc a
  have ht : Tendsto (fun n => (φ n : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp hφ.tendsto_atTop
  obtain ⟨n, hn, hn'⟩ :=
    ((hlim.eventually hK).and (ht.eventually (eventually_ge_atTop K))).exists
  have hkn : K ≤ (φ n : ℝ) + 1 := by linarith
  exact hfail (φ n) (hmono K _ (x (φ n)) hkn hn)

private lemma sidePoint_global (hs : Shape μ T H) (hm : Highest H N)
    (hd : Offset T H D) :
    ∃ K : ℝ, 0 < K ∧ ∀ y, sidePoint H D N K y := by
  obtain ⟨K, hK, hbound⟩ :=
    side_compact_bound (sidePoint H D N) T
      (fun _ _ _ hkl h => sidePoint_mono hkl h)
      (sidePoint_local hs hm hd)
  refine ⟨K, hK, ?_⟩
  intro y
  obtain ⟨n, hn, _⟩ := existsUnique_add_zsmul_mem_Ico hs.period_pos y 0
  have hmem : y + n • T ∈ Ico (0 : ℝ) T := by simpa using hn
  have hpoint := hbound (y + n • T) ⟨hmem.1, hmem.2.le⟩
  unfold sidePoint at hpoint ⊢
  rw [hs.periodic.zsmul n y, hd.periodic.zsmul n y] at hpoint
  exact hpoint

theorem proveSideGap : SideGap := by
  classical
  intro μ T H D N hs hm hd
  obtain ⟨K, hK, hbound⟩ := sidePoint_global hs hm hd
  let S : Finset (ℕ × ℕ) :=
    ((Finset.range (N+1)).product (Finset.range (N+1))).filter
      (fun p => 0 < p.2 ∧ p.2 < p.1 ∧ p.1 ≤ N ∧ Side H D p.1 p.2)
  refine ⟨S, K, hK, ?_, ?_⟩
  · intro p hp
    exact (Finset.mem_filter.mp hp).2
  · intro y
    rcases hbound y with h | ⟨d, j, hj, hjd, hdN, hside, s, h₁, h₂⟩
    · exact Or.inl h
    · have hmem : (d, j) ∈ S := by
        apply Finset.mem_filter.mpr
        refine ⟨Finset.mem_product.mpr ⟨?_, ?_⟩, hj, hjd, hdN, hside⟩
        · exact Finset.mem_range.mpr (show d < N + 1 by omega)
        · exact Finset.mem_range.mpr (show j < N + 1 by omega)
      exact Or.inr ⟨(d, j), hmem, s, h₁, h₂⟩

end PrimePeriod.Rigidity
