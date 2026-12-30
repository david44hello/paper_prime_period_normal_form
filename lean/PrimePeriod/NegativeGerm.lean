-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import PrimePeriod.SideEstimates
public import PrimePeriod.RigidityProfile
@[expose] public section
noncomputable section
open Set Real Filter Topology
namespace PrimePeriod.Crossing

private theorem side_ray_tendsto (a e : ℝ) :
    Tendsto (fun s : ℝ => a + e*s) (𝓝 0) (𝓝 a) := by
  have h : Continuous (fun s : ℝ => a + e*s) := by fun_prop
  simpa only [mul_zero, add_zero] using h.tendsto 0

private theorem side_offset_germ {T a e : ℝ} {H D : ℝ → ℝ}
    (ho : Offset T H D) (ha : H a = 0) (h0 : D a = 0)
    (he : e = 1 ∨ e = -1) :
    ∃ F : ℝ → ℝ, AnalyticAt ℝ F a ∧ F a = 0 ∧
      ∀ᶠ s : ℝ in 𝓝[>] 0, -D (a+e*s) = F (a+e*s) := by
  have hpos : ∀ᶠ s : ℝ in 𝓝[>] 0, 0 < s := self_mem_nhdsWithin
  obtain ⟨S, haS, hS, hside⟩ :
      ∃ S : Set ℝ, a ∈ S ∧
        (∃ F : ℝ → ℝ, AnalyticAt ℝ F a ∧ D =ᶠ[𝓝[S] a] F) ∧
        (∀ᶠ s : ℝ in 𝓝[>] 0, a + e*s ∈ S) := by
    rcases he with rfl | rfl
    · refine ⟨Ici a, le_rfl, ho.right a ha, ?_⟩
      filter_upwards [hpos] with s hs
      change a ≤ a + 1*s
      linarith
    · refine ⟨Iic a, le_rfl, ho.left a ha, ?_⟩
      filter_upwards [hpos] with s hs
      change a + (-1)*s ≤ a
      linarith
  obtain ⟨F, hF, hDF⟩ := hS
  have hEq : ∀ᶠ x in 𝓝 a, x ∈ S → D x = F x :=
    eventually_nhdsWithin_iff.mp hDF
  have hFa : F a = 0 := (hEq.self_of_nhds haS).symm.trans h0
  refine ⟨fun x => -F x, hF.neg, by simp [hFa], ?_⟩
  have ht : Tendsto (fun s : ℝ => a + e*s) (𝓝[>] 0) (𝓝 a) :=
    (side_ray_tendsto a e).mono_left nhdsWithin_le_nhds
  filter_upwards [hside, ht.eventually hEq] with s hs hx
  exact congrArg Neg.neg (hx hs)

private theorem side_ray_factor {a e : ℝ} {F : ℝ → ℝ} {k : ℕ}
    (hF : AnalyticAt ℝ F a) (hk : analyticOrderAt F a = (k : ℕ∞))
    (he : e = 1 ∨ e = -1) :
    ∃ f : ℝ → ℝ, DifferentiableAt ℝ f 0 ∧ f 0 ≠ 0 ∧
      ∀ᶠ s : ℝ in 𝓝 0, F (a+e*s) = s^k * f s := by
  have hex : ∃ g : ℝ → ℝ, AnalyticAt ℝ g a ∧ g a ≠ 0 ∧
      ∀ᶠ x in 𝓝 a, F x = (x-a)^k • g x := by
    exact hF.analyticOrderAt_eq_natCast.mp hk
  obtain ⟨g, hg, hg0, hfg⟩ := hex
  refine ⟨fun s => e^k * g (a+e*s), ?_, ?_, ?_⟩
  · have hlin : DifferentiableAt ℝ (fun s : ℝ => a + e*s) 0 := by
      fun_prop
    have hga : DifferentiableAt ℝ g (a+e*0) := by
      simpa only [mul_zero, add_zero] using hg.differentiableAt
    have hcomp : DifferentiableAt ℝ (fun s : ℝ => g (a+e*s)) 0 :=
      hga.comp 0 hlin
    exact (show DifferentiableAt ℝ (fun _ : ℝ => e^k) 0 by fun_prop).mul hcomp
  · have he0 : e ≠ 0 := by
      rcases he with rfl | rfl <;> norm_num
    simpa only [mul_zero, add_zero] using mul_ne_zero (pow_ne_zero k he0) hg0
  · filter_upwards [(side_ray_tendsto a e).eventually hfg] with s hs
    change F (a+e*s) = (a+e*s-a)^k • g (a+e*s) at hs
    change F (a+e*s) = s^k * (e^k * g (a+e*s))
    rw [hs, smul_eq_mul, show a+e*s-a = e*s by ring, mul_pow]
    ring

private theorem side_depth_factor {T a e : ℝ} {H D : ℝ → ℝ}
    (ho : Offset T H D) (ha : H a = 0) (h0 : D a = 0)
    (he : e = 1 ∨ e = -1) :
    (∀ᶠ s : ℝ in 𝓝[>] 0, 0 ≤ D (a+e*s)) ∨
    ∃ (j : ℕ) (f : ℝ → ℝ), 0 < j ∧ DifferentiableAt ℝ f 0 ∧ 0 < f 0 ∧
      ∀ᶠ s : ℝ in 𝓝[>] 0, -D (a+e*s) = s^j * f s := by
  obtain ⟨F, hF, hFa, hDF⟩ := side_offset_germ ho ha h0 he
  have hpos : ∀ᶠ s : ℝ in 𝓝[>] 0, 0 < s := self_mem_nhdsWithin
  by_cases htop : analyticOrderAt F a = ⊤
  · left
    have hzero : ∀ᶠ x in 𝓝 a, F x = 0 :=
      analyticOrderAt_eq_top.mp htop
    have ht : Tendsto (fun s : ℝ => a + e*s) (𝓝[>] 0) (𝓝 a) :=
      (side_ray_tendsto a e).mono_left nhdsWithin_le_nhds
    filter_upwards [hDF, ht.eventually hzero] with s h₁ h₂
    have hz : -D (a+e*s) = 0 := h₁.trans h₂
    linarith only [hz]
  obtain ⟨j, hj⟩ : ∃ j : ℕ, analyticOrderAt F a = (j : ℕ∞) :=
    ⟨(analyticOrderAt F a).toNat, (ENat.coe_toNat htop).symm⟩
  obtain ⟨f, hf, hf0, hfac⟩ := side_ray_factor hF hj he
  have hjpos : 0 < j := by
    apply Nat.pos_of_ne_zero
    intro h
    apply hf0
    simpa only [h, pow_zero, one_mul, mul_zero, add_zero, hFa] using
      hfac.self_of_nhds.symm
  have hterm : ∀ᶠ s : ℝ in 𝓝[>] 0, -D (a+e*s) = s^j * f s := by
    filter_upwards [hDF, hfac.filter_mono nhdsWithin_le_nhds] with s h₁ h₂
    exact h₁.trans h₂
  rcases lt_or_gt_of_ne hf0 with hneg | hpositive
  · left
    have hfn : ∀ᶠ s : ℝ in 𝓝[>] 0, f s < 0 :=
      (hf.continuousAt.eventually (Iio_mem_nhds hneg)).filter_mono
        nhdsWithin_le_nhds
    filter_upwards [hpos, hterm, hfn] with s hs heq hfs
    have hn : -D (a+e*s) < 0 := by
      rw [heq]
      exact mul_neg_of_pos_of_neg (pow_pos hs j) hfs
    linarith only [hn]
  · exact Or.inr ⟨j, f, hjpos, hf, hpositive, hterm⟩

private theorem side_root_factor {μ T a e : ℝ} {N d : ℕ} {H : ℝ → ℝ}
    (hp : Profile μ T H N) (ha : AtIndex H a d)
    (he : e = 1 ∨ e = -1) :
    ∃ g : ℝ → ℝ, DifferentiableAt ℝ g 0 ∧ 0 < g 0 ∧
      (∀ᶠ s : ℝ in 𝓝[>] 0, H (a+e*s) = s^(2*d) * g s) ∧
      Tendsto (fun s : ℝ => sqrt (H (a+e*s)) / s^d)
        (𝓝[>] 0) (𝓝 (sqrt (g 0))) := by
  obtain ⟨g, hg, hg0, hfac⟩ := side_ray_factor (hp.analytic a) ha.2 he
  have hpos : ∀ᶠ s : ℝ in 𝓝[>] 0, 0 < s := self_mem_nhdsWithin
  have hH : ∀ᶠ s : ℝ in 𝓝[>] 0, H (a+e*s) = s^(2*d) * g s :=
    hfac.filter_mono nhdsWithin_le_nhds
  have hgl : Tendsto g (𝓝[>] 0) (𝓝 (g 0)) :=
    hg.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  have hgpos : 0 < g 0 := by
    refine lt_of_le_of_ne ?_ hg0.symm
    apply ge_of_tendsto hgl
    filter_upwards [hpos, hH] with s hs heq
    by_contra! hneg
    have hlt := mul_neg_of_pos_of_neg (pow_pos hs (2*d)) hneg
    rw [← heq] at hlt
    exact (hp.nonneg _).not_gt hlt
  refine ⟨g, hg, hgpos, hH, ?_⟩
  have hsqrt : Tendsto (fun s => sqrt (g s)) (𝓝[>] 0) (𝓝 (sqrt (g 0))) :=
    (Real.continuous_sqrt.tendsto (g 0)).comp hgl
  apply hsqrt.congr'
  filter_upwards [hpos, hH] with s hs heq
  change sqrt (g s) = sqrt (H (a+e*s)) / s^d
  symm
  apply (div_eq_iff (pow_pos hs d).ne').mpr
  rw [heq, Nat.mul_comm 2 d, pow_mul, Real.sqrt_mul (sq_nonneg _),
    Real.sqrt_sq (pow_nonneg hs.le d), mul_comm]

private theorem side_linear_control {f : ℝ → ℝ}
    (hf : DifferentiableAt ℝ f 0) (hf0 : 0 < f 0) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ s : ℝ in 𝓝[>] 0,
      f 0 - C*s ≤ f s ∧ f s ≤ f 0 + C*s := by
  obtain ⟨B, hB, hrel⟩ := relative_germ hf hf0
  have hpos : ∀ᶠ s : ℝ in 𝓝[>] 0, 0 < s := self_mem_nhdsWithin
  refine ⟨B * f 0, mul_pos hB hf0, ?_⟩
  filter_upwards [hpos, hrel.filter_mono nhdsWithin_le_nhds] with s hs hh
  rw [sub_zero, abs_of_pos hs] at hh
  constructor
  · rcases le_total (f s) (f 0) with hle | hle
    · have haux := mul_le_mul_of_nonneg_left hle (mul_pos hB hs).le
      linear_combination hh.2 + haux
    · exact (sub_le_self _ (mul_pos (mul_pos hB hf0) hs).le).trans hle
  · linear_combination hh.1

theorem negative_side {μ T a e : ℝ} {N d : ℕ} {H D : ℝ → ℝ}
    (hp : Profile μ T H N) (ho : Offset T H D) (ha : AtIndex H a d)
    (hd : 0 < d) (h0 : D a = 0) (he : e = 1 ∨ e = -1) :
    (∀ᶠ s : ℝ in 𝓝[>] 0, 0 ≤ D (a+e*s)) ∨
    ∃ j A c K, 0 < K ∧ Side H D a d j A c ∧
      ∀ᶠ s : ℝ in 𝓝[>] 0, LocalModel d j A c K s (sqrt (H (a+e*s))) (D (a+e*s)) := by
  rcases side_depth_factor ho ha.1 h0 he with hnonneg | ⟨j, f, hj, hf, hf0, hD⟩
  · exact Or.inl hnonneg
  right
  obtain ⟨g, hg, hg0, hH, hroot⟩ := side_root_factor hp ha he
  obtain ⟨C, hC, hCf⟩ := side_linear_control hf hf0
  obtain ⟨B, hB, hBg⟩ := side_linear_control hg hg0
  let A := sqrt (g 0)
  have hA : 0 < A := Real.sqrt_pos.2 hg0
  have hA2 : A^2 = g 0 := Real.sq_sqrt hg0.le
  have hpos : ∀ᶠ s : ℝ in 𝓝[>] 0, 0 < s := self_mem_nhdsWithin
  have hdepth : Tendsto (fun s : ℝ => -D (a+e*s) / s^j)
      (𝓝[>] 0) (𝓝 (f 0)) := by
    have hl : Tendsto f (𝓝[>] 0) (𝓝 (f 0)) :=
      hf.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
    apply hl.congr'
    filter_upwards [hpos, hD] with s hs heq
    change f s = -D (a+e*s) / s^j
    symm
    apply (div_eq_iff (pow_pos hs j).ne').mpr
    exact heq.trans (mul_comm _ _)
  let K := max (2/A) (max (f 0 + C) B)
  have hkA : 2/A ≤ K := le_max_left _ _
  have hkf : f 0 + C ≤ K :=
    le_trans (le_max_left _ _) (le_max_right _ _)
  have hkB : B ≤ K :=
    le_trans (le_max_right _ _) (le_max_right _ _)
  have hK : 0 < K := lt_of_lt_of_le hB hkB
  have hkC : C ≤ K := by linarith only [hf0, hkf]
  refine ⟨j, A, f 0, K, hK,
    ⟨ha, h0, hj, hA, hf0, e, he, hroot, hdepth⟩, ?_⟩
  have hsmall : ∀ᶠ s : ℝ in 𝓝[>] 0, s < 1 :=
    mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds zero_lt_one)
  have hlower : ∀ᶠ s : ℝ in 𝓝[>] 0, A/2 < sqrt (H (a+e*s)) / s^d :=
    hroot.eventually (Ioi_mem_nhds (half_lt_self hA))
  filter_upwards [hpos, hsmall, hlower, hH, hD, hCf, hBg] with
    s hs hs1 hlow hHs hDs hfs hgs
  have hds := pow_pos hs d
  have hjs := pow_pos hs j
  refine ⟨hs, hs1.le, ?_, ?_, ?_, ?_⟩
  · calc
      s^d = (2/A) * (A/2 * s^d) := by
        field_simp <;> ring
      _ ≤ (2/A) * sqrt (H (a+e*s)) :=
        mul_le_mul_of_nonneg_left ((lt_div_iff₀ hds).mp hlow).le
          (by positivity)
      _ ≤ K * sqrt (H (a+e*s)) :=
        mul_le_mul_of_nonneg_right hkA (Real.sqrt_nonneg _)
  · rw [hDs, mul_comm (s^j)]
    apply mul_le_mul_of_nonneg_right _ hjs.le
    have hcs := mul_le_mul_of_nonneg_left hs1.le hC.le
    linarith only [hfs.2, hcs, hkf]
  · rw [hDs, mul_comm (s^j)]
    apply mul_le_mul_of_nonneg_right _ hjs.le
    linarith only [hfs.2, mul_le_mul_of_nonneg_right hkC hs.le]
  · rw [hA2, Real.sq_sqrt (hp.nonneg _), hHs, mul_comm (s^(2*d))]
    apply mul_le_mul_of_nonneg_right _ (pow_pos hs (2*d)).le
    linarith only [hgs.1, mul_le_mul_of_nonneg_right hkB hs.le]

end PrimePeriod.Crossing
