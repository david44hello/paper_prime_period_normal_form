-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Mathlib
public import PrimePeriod.CrossingLocal

@[expose] public section

noncomputable section
open Filter Set MeasureTheory
open scoped Topology NNReal
namespace PrimePeriod.Crossing

open Asymptotics

def localPeak (f : ℝ → ℝ → ℝ → ℝ) (μ a : ℝ) (H D χ : ℝ → ℝ) (R s : ℝ) :=
  χ s * f (R * Real.exp (μ*s)) (Real.sqrt (H (a+s))) (D (a+s))

def Window (μ a : ℝ) (H D : ℝ → ℝ) (d : ℕ) (A K ρ : ℝ) : Prop :=
  ∀ s : ℝ, |s| ≤ ρ → 1+K*|s| ≤ 2 ∧
    Rel (1+K*|s|) (Real.exp (μ*s)*Real.sqrt (H (a+s))) (A*|s|^d) ∧
    Rel (1+K*|s|) (Real.exp (μ*s)*D (a+s)) (D a)

variable {μ T a A K ρ δ : ℝ} {H D χ : ℝ → ℝ} {d N : ℕ}

theorem exists_window (hp : Profile μ T H N) (ho : Offset T H D)
    (hi : AtIndex H a d) (hd : 0 < D a) :
    ∃ A K ρ : ℝ, 0 < A ∧ 0 < K ∧ 0 < ρ ∧ ρ ≤ 1 ∧
      Tendsto (fun x => Real.sqrt (H x) / |x-a|^d) (𝓝[≠] a) (𝓝 A) ∧
      Window μ a H D d A K ρ := by
  obtain ⟨A,J,hA,hJ,hl,hj⟩ := root_relative hp hi
  obtain ⟨L,hL,hk⟩ := offset_relative ho hi.1 hd μ
  have ht : ∀ᶠ x in 𝓝 a, 1+(J+L)*|x-a| < 2 :=
    (show Continuous (fun x : ℝ => 1+(J+L)*|x-a|) by fun_prop).continuousAt.eventually
      (gt_mem_nhds (by simp))
  obtain ⟨ε,hε,he⟩ := Metric.eventually_nhds_iff.mp (ht.and (hj.and hk))
  refine ⟨A,J+L,min 1 (ε/2),hA,by positivity, by positivity,min_le_left _ _,hl,?_⟩
  intro s hs
  have hx : dist (a+s) a < ε := by
    rw [Real.dist_eq, add_sub_cancel_left]
    linarith [(le_min_iff.mp hs).2]
  have he' := he hx
  simp only [add_sub_cancel_left] at he'
  obtain ⟨ht',hr,hd'⟩ := he'
  refine ⟨ht'.le, hr.mono (by positivity) (by positivity) ?_,
    hd'.mono (hd'.of_pos (by positivity) hd).le hd.le ?_⟩ <;> nlinarith [abs_nonneg s]

theorem window_error (hw : Window μ a H D d A K ρ) (hK : 0 < K)
    (hA : 0 < A) (hd : 0 < D a) (hχ : ∀ s, χ s ∈ Icc (0:ℝ) 1)
    (hone : ∀ᶠ s in 𝓝 (0:ℝ), χ s = 1) :
    ∃ C : ℝ, 0 < C ∧ ∀ R, 0 < R → ∀ s, |s| ≤ ρ →
      |localPeak peak μ a H D χ R s - frozen d A (D a) R s| ≤
        C * (|s| * frozen d A (D a) R s) ∧
      |localPeak logPeak μ a H D χ R s - logPeak R (A*|s|^d) (D a)| ≤
        C * (|s| * frozen d A (D a) R s) := by
  obtain ⟨ε,hε,he⟩ := Metric.eventually_nhds_iff.mp hone
  refine ⟨32*(K+ε⁻¹),by positivity,?_⟩
  intro R hR s hs
  obtain ⟨hr,hx,hz⟩ := hw s hs
  have hp : 0 < D (a+s) := pos_of_mul_pos_right
    (hz.of_pos (by positivity) hd) (Real.exp_pos _).le
  let r := max (1+K*|s|) (2-χ s)
  have h1 : 1+K*|s| ≤ r := le_max_left _ _
  have h2 : 2-χ s ≤ r := le_max_right _ _
  have h3 : 1 ≤ r := by nlinarith [abs_nonneg s]
  have h4 : r ≤ 2 := max_le hr (by linarith [(hχ s).1])
  have h5 : r-1 ≤ (K+ε⁻¹)*|s| := by
    rw [sub_le_iff_le_add]
    apply max_le
    · nlinarith [mul_nonneg (inv_pos.mpr hε).le (abs_nonneg s)]
    · rcases lt_or_ge |s| ε with ht | ht
      · rw [he (by simpa [Real.dist_eq] using ht)]
        nlinarith [mul_nonneg (show 0 ≤ K+ε⁻¹ by positivity) (abs_nonneg s)]
      · have hle := mul_le_mul_of_nonneg_left ht (inv_pos.mpr hε).le
        rw [inv_mul_cancel₀ hε.ne'] at hle
        nlinarith [(hχ s).1, mul_nonneg hK.le (abs_nonneg s)]
  have hx' := (hx.mono (by positivity) (by positivity) h1).scale hR.le
  have hz' := (hz.mono (by positivity) hd.le h1).scale hR.le
  rw [← mul_assoc R] at hx' hz'
  have hb := local_errors (mul_pos hR (Real.exp_pos _)) hp (Real.sqrt_nonneg _) hR hd
    (by positivity) h3 h4 hx' hz' (hχ s).1 (hχ s).2 (by linarith)
  have hb' : 32*(r-1)*peak R (A*|s|^d) (D a) ≤
      32*(K+ε⁻¹) * (|s| * frozen d A (D a) R s) := by
    unfold frozen
    linarith [mul_le_mul_of_nonneg_right h5 (peak_pos hR hd (A*|s|^d)).le]
  exact ⟨hb.1.trans hb', hb.2.trans hb'⟩

theorem integrated_error (hd : 2 ≤ d) (ha : 0 < δ) (ha' : δ ≤ 1)
    (hA : 0 < A) (hD : 0 < D a) (hK : 0 < K)
    {F G : ℝ → ℝ → ℝ} (hf : ∀ R, Measurable (F R))
    (hg : ∀ R, 0 < R → Integrable (G R)) (hb : ∀ R, 0 < R → ∀ s, |G R s| ≤ frozen d A (D a) R s)
    (he : ∀ R, 0 < R → ∀ s, |s| ≤ δ →
      |F R s - G R s| ≤ K * (|s| * frozen d A (D a) R s)) :
    (fun R => (∫ s in -δ..δ, F R s) - ∫ s, G R s) =O[atTop]
      (fun R : ℝ => R ^ loss d * Real.log (2*R)) := by
  apply IsBigO.of_bound (4*K*envelope A (D a) + |tail δ A (D a) d|)
  filter_upwards [eventually_ge_atTop 1, Real.tendsto_log_atTop.eventually
    (eventually_ge_atTop 1)] with R hR hlog
  have hR' : 0 < R := by linarith
  have hi : IntervalIntegrable (F R) volume (-δ) δ := by
    apply ((frozen_integrable hd hA hD hR').const_mul (K+1)).intervalIntegrable.mono_fun'
      (hf R).aestronglyMeasurable
    rw [uIoc_of_le (by linarith)]
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
    have hs' : |s| ≤ δ := abs_le.mpr ⟨hs.1.le, hs.2⟩
    have hp : 0 < frozen d A (D a) R s := peak_pos hR' hD _
    rw [Real.norm_eq_abs]
    nlinarith [abs_sub_abs_le_abs_sub (F R s) (G R s), he R hR' s hs', hb R hR' s,
      mul_le_mul_of_nonneg_left (hs'.trans ha') (mul_pos hK hp).le]
  have hw := peak_error hd ha ha' hA hD hR hK.le hi (hg R hR') (hb R hR')
    (fun s hs => he R hR' s (abs_le.mpr ⟨hs.1.le,hs.2⟩))
  have hd' : 2 ≤ (d:ℝ) := by exact_mod_cast hd
  have hpos : 0 ≤ loss d := by unfold loss beta; field_simp; linarith
  have hw' := one_le_mul_of_one_le_of_one_le (Real.one_le_rpow hR hpos)
    (hlog.trans (Real.log_le_log hR' (show R ≤ 2*R by linarith)))
  rw [Real.norm_eq_abs, Real.norm_of_nonneg (zero_le_one.trans hw')]
  apply hw.trans
  linarith [le_abs_self (tail δ A (D a) d),
    le_mul_of_one_le_right (abs_nonneg (tail δ A (D a) d)) hw']

/-- Both estimates of (peakcost), with a fixed cutoff, or χ identically one.
    The leading constant is strictly positive and uses the analytic root germ. -/
theorem peakcost (hp : Profile μ T H N) (ho : Offset T H D)
    (hi : AtIndex H a d) (hD : 0 < D a) (hd : 2 ≤ d) :
    ∃ A ρ : ℝ, 0 < A ∧ 0 < ρ ∧ 0 < coeff d A (D a) ∧
      Tendsto (fun x => Real.sqrt (H x) / |x-a|^d) (𝓝[≠] a) (𝓝 A) ∧
      ∀ δ, 0 < δ → δ ≤ ρ → ∀ χ : ℝ → ℝ, Measurable χ →
      (∀ s, χ s ∈ Icc (0:ℝ) 1) → (∀ᶠ s in 𝓝 (0:ℝ), χ s = 1) →
      ((fun R => (∫ s in -δ..δ, localPeak peak μ a H D χ R s) -
        coeff d A (D a) * R ^ beta d) =O[atTop] (fun R : ℝ => R ^ loss d * Real.log (2*R))) ∧
      ((fun R => (∫ s in -δ..δ, localPeak logPeak μ a H D χ R s) -
        beta d * coeff d A (D a) * R ^ beta d) =O[atTop]
        (fun R : ℝ => R ^ loss d * Real.log (2*R))) := by
  obtain ⟨A,K,ρ,hA,hK,hρ,hρ',hl,hw⟩ := exists_window hp ho hi hD
  refine ⟨A,ρ,hA,hρ,coeff_pos hd hA hD,hl,?_⟩
  intro δ hδ hδ' χ hm hχ hone
  obtain ⟨C,hC,he⟩ := window_error hw hK hA hD hχ hone
  have hH : Continuous H := continuous_iff_continuousAt.mpr fun x => (hp.analytic x).continuousAt
  have hDc := ho.continuous
  have hb : ∀ R, 0 < R → ∀ s : ℝ, |logPeak R (A*|s|^d) (D a)| ≤ frozen d A (D a) R s := by
    intro R hR s
    have h := logPeak_bounds hR (show 0 ≤ A*|s|^d by positivity) hD
    rw [abs_of_nonneg h.1]
    exact h.2
  constructor
  · have hx := integrated_error hd hδ (hδ'.trans hρ') hA hD hC
      (F := localPeak peak μ a H D χ) (G := frozen d A (D a))
      (by intro R; unfold localPeak peak q; fun_prop)
      (fun _ hR => frozen_integrable hd hA hD hR)
      (fun _ hR _ => le_of_eq (abs_of_pos (peak_pos hR hD _)))
      (fun R hR s hs => (he R hR s (hs.trans hδ')).1)
    apply hx.congr' _ EventuallyEq.rfl
    filter_upwards [eventually_gt_atTop 0] with R hR
    rw [frozen_integral (by omega) hR]
  · have hx := integrated_error hd hδ (hδ'.trans hρ') hA hD hC
      (F := localPeak logPeak μ a H D χ) (G := fun R s => logPeak R (A*|s|^d) (D a))
      (by intro R; unfold localPeak logPeak peak q; fun_prop)
      (by
        intro R hR
        apply (frozen_integrable hd hA hD hR).mono'
        · apply Measurable.aestronglyMeasurable
          unfold logPeak peak q
          fun_prop
        · exact ae_of_all _ fun s => by rw [Real.norm_eq_abs]; exact hb R hR s)
      hb (fun R hR s hs => (he R hR s (hs.trans hδ')).2)
    apply hx.congr' _ EventuallyEq.rfl
    filter_upwards [eventually_gt_atTop 0] with R hR
    rw [frozen_log_integral hd hA hD hR]


theorem simple_frozen_bound (hA : 0 < A) (hD : 0 < D a) {R : ℝ}
    (hR : 0 < R) (s : ℝ) :
    frozen 1 A (D a) R s ≤ (Real.sqrt (2*D a) + D a/A) *
      ((Real.sqrt R)⁻¹ + |s|)⁻¹ := by
  have hb := peak_bounds hR (show 0 ≤ A*|s|^1 by positivity) hD
  have h1 : frozen 1 A (D a) R s * (Real.sqrt R)⁻¹ ≤ Real.sqrt (2*D a) := by
    rw [← div_eq_mul_inv, div_le_iff₀ (by positivity), ← Real.sqrt_mul (by positivity)]
    exact hb.1.trans (Real.sqrt_le_sqrt (by linarith))
  have h2 : frozen 1 A (D a) R s * |s| ≤ D a/A := by
    rw [le_div_iff₀ hA, mul_assoc, mul_comm _ A]
    simpa only [frozen, pow_one] using hb.2
  rw [← div_eq_mul_inv, le_div_iff₀ (by positivity), mul_add]
  exact add_le_add h1 h2

theorem simple_cost {F G : ℝ → ℝ → ℝ}
    (hA : 0 < A) (hD : 0 < D a) (hK : 0 < K) (hδ : 0 < δ) (hδ' : δ ≤ 1)
    (hb : ∀ R, 0 < R → ∀ s, |G R s| ≤ frozen 1 A (D a) R s)
    (he : ∀ R, 0 < R → ∀ s, |s| ≤ δ →
      |F R s - G R s| ≤ K * (|s| * frozen 1 A (D a) R s)) :
    (fun R => ∫ s in -δ..δ, F R s) =O[atTop] (fun R : ℝ => Real.log (2*R)) := by
  let C := Real.sqrt (2*D a) + D a/A
  have hC : 0 < C := by unfold C; positivity
  apply IsBigO.of_bound ((K+1)*C*2)
  filter_upwards [eventually_ge_atTop 1] with R hR
  have hR' : 0 < R := by linarith
  have hs : ((Real.sqrt R)⁻¹)⁻¹ ≤ R := by
    rw [inv_inv, Real.sqrt_eq_rpow]
    exact Real.rpow_le_self_of_one_le hR (by norm_num)
  rw [Real.norm_eq_abs, Real.norm_of_nonneg (Real.log_nonneg (by linarith)), mul_assoc _ 2]
  apply log_kernel_bound hδ hδ' (by positivity) hR hs (by positivity)
  intro s hh
  have hs' : |s| ≤ δ := abs_le.mpr ⟨hh.1.le,hh.2⟩
  have hp : 0 < frozen 1 A (D a) R s := peak_pos hR' hD _
  rw [mul_assoc (K+1)]
  apply le_trans _ (mul_le_mul_of_nonneg_left (simple_frozen_bound hA hD hR' s)
    (show 0 ≤ K+1 by positivity))
  nlinarith [abs_sub_abs_le_abs_sub (F R s) (G R s), he R hR' s hs', hb R hR' s,
    mul_le_mul_of_nonneg_left (hs'.trans hδ') (mul_pos hK hp).le]

/-- The borderline d=1 case of (peakcost). -/
theorem peakcost_one (hp : Profile μ T H N) (ho : Offset T H D)
    (hi : AtIndex H a 1) (hD : 0 < D a) :
    ∃ ρ : ℝ, 0 < ρ ∧ ∀ δ, 0 < δ → δ ≤ ρ → ∀ χ : ℝ → ℝ, Measurable χ →
      (∀ s, χ s ∈ Icc (0:ℝ) 1) → (∀ᶠ s in 𝓝 (0:ℝ), χ s = 1) →
      ((fun R => ∫ s in -δ..δ, localPeak peak μ a H D χ R s) =O[atTop]
        (fun R : ℝ => Real.log (2*R))) ∧
      ((fun R => ∫ s in -δ..δ, localPeak logPeak μ a H D χ R s) =O[atTop]
        (fun R : ℝ => Real.log (2*R))) := by
  obtain ⟨A,K,ρ,hA,hK,hρ,hρ',_,hw⟩ := exists_window hp ho hi hD
  refine ⟨ρ,hρ,?_⟩
  intro δ hδ hδ' χ _ hχ hone
  obtain ⟨C,hC,he⟩ := window_error hw hK hA hD hχ hone
  constructor
  · exact simple_cost (G := frozen 1 A (D a)) hA hD hC hδ (hδ'.trans hρ')
      (fun _ hR _ => le_of_eq (abs_of_pos (peak_pos hR hD _)))
      (fun R hR s hs => (he R hR s (hs.trans hδ')).1)
  · apply simple_cost (G := fun R s => logPeak R (A*|s|^1) (D a)) hA hD hC hδ (hδ'.trans hρ')
      _ (fun R hR s hs => (he R hR s (hs.trans hδ')).2)
    intro R hR s
    have h := logPeak_bounds hR (show 0 ≤ A*|s|^1 by positivity) hD
    rw [abs_of_nonneg h.1]
    exact h.2


/-- The local integrals, including those for d = 1, exist as Lebesgue
    integrals for a bounded measurable cutoff on any strict interval. -/
theorem local_integrable (hH : Continuous H) (hD : Continuous D) (hδ : 0 < δ)
    (hd : ∀ s ∈ Icc (-δ) δ, 0 < D (a+s)) (hm : Measurable χ)
    (hχ : ∀ s, χ s ∈ Icc (0:ℝ) 1) (μ : ℝ) {R : ℝ} (hR : 0 < R) :
    IntervalIntegrable (localPeak peak μ a H D χ R) volume (-δ) δ ∧
    IntervalIntegrable (localPeak logPeak μ a H D χ R) volume (-δ) δ := by
  let f := fun s => peak (R * Real.exp (μ*s)) (Real.sqrt (H (a+s))) (D (a+s))
  have hc : Continuous f := by unfold f peak q; fun_prop
  have hi := hc.intervalIntegrable (-δ) δ (μ := volume)
  have bound : ∀ᵐ s ∂volume.restrict (uIoc (-δ) δ),
      ‖localPeak peak μ a H D χ R s‖ ≤ f s ∧
      ‖localPeak logPeak μ a H D χ R s‖ ≤ f s := by
    rw [uIoc_of_le (by linarith)]
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
    have hs' := hd s ⟨hs.1.le,hs.2⟩
    have hb := logPeak_bounds (mul_pos hR (Real.exp_pos (μ*s)))
      (Real.sqrt_nonneg (H (a+s))) hs'
    unfold localPeak f
    rw [Real.norm_of_nonneg (mul_nonneg (hχ s).1 (hb.1.trans hb.2)),
        Real.norm_of_nonneg (mul_nonneg (hχ s).1 hb.1)]
    exact ⟨mul_le_of_le_one_left (hb.1.trans hb.2) (hχ s).2,
      (mul_le_of_le_one_left hb.1 (hχ s).2).trans hb.2⟩
  constructor
  · exact hi.mono_fun' (hm.mul hc.measurable).aestronglyMeasurable (bound.mono fun _ h => h.1)
  · refine hi.mono_fun' (Measurable.aestronglyMeasurable ?_) (bound.mono fun _ h => h.2)
    unfold localPeak logPeak peak q
    fun_prop

end PrimePeriod.Crossing
end
