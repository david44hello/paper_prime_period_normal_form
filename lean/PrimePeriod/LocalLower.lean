-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import PrimePeriod.CompactSides
@[expose] public section
noncomputable section
open Set Filter Real Topology
namespace PrimePeriod.Crossing
variable {H D : ℝ → ℝ} {n N : ℕ} {μ T a c B K C ε u y : ℝ}

theorem control_nonneg (hn : 4 ≤ n) {s : Set ℝ} (hx : ∀ x ∈ s, 0 ≤ D x) :
    Control H D n s := by
  exact control_of_ratio hn one_pos fun x h ↦
    (neg_nonpos.mpr (hx x h)).trans (by rw [one_mul]; exact sqrt_nonneg _)

theorem control_regular_near (hn : 4 ≤ n) (hp : Profile μ T H N) (ho : Offset T H D)
    (hz : H a ≠ 0) : ∃ s ∈ 𝓝 a, Control H D n s := by
  let K := |D a| / sqrt (H a) + 1
  have hp0 : 0 < sqrt (H a) := sqrt_pos_of_pos (lt_of_le_of_ne (hp.nonneg a) (Ne.symm hz))
  have hK : 0 < K := by unfold K; positivity
  have he : -D a < K * sqrt (H a) := by
    rw [show K * sqrt (H a) = |D a| + sqrt (H a) by
      unfold K; rw [add_mul,div_mul_cancel₀ _ hp0.ne',one_mul]]
    linarith [neg_le_abs (D a)]
  have hc : ContinuousAt (fun x ↦ K * sqrt (H x)) a :=
    continuousAt_const.mul (hp.analytic a).continuousAt.sqrt
  have hh : ∀ᶠ x in 𝓝 a, -D x < K * sqrt (H x) :=
    ho.continuous.continuousAt.neg.eventually_lt hc he
  exact ⟨{x | -D x < K * sqrt (H x)},hh,control_of_ratio hn hK fun _ h ↦ LT.lt.le h⟩

theorem Control.localEstimate (h : Control H D n univ) (hc : 0 < c) :
    ∃ B₀ > 0, ∀ B ≥ B₀, ∃ K > 0, LocalEstimate H D n (gVal B c (beta n) H D) K := by
  obtain ⟨⟨C,hC,hr⟩,hs⟩ := h
  refine ⟨max 1 (4*C),one_pos.trans_le (le_max_left _ _),?_⟩
  intro B hB
  obtain ⟨hb,hbig⟩ := max_le_iff.mp hB
  have hB' := one_pos.trans_le hb
  obtain ⟨K,hK,hl⟩ := hs B hB'
  refine ⟨K,hK,?_⟩
  intro ε he
  filter_upwards [tendsto_log_atTop.eventually (hl ε he),
    tendsto_log_atTop.eventually (eventually_gt_atTop 2), eventually_gt_atTop 0]
    with m hlow hm hm0 y
  have h2 : 2 < log m := hm
  have hmg : m = exp (log m) := (exp_log hm0).symm
  have hg : gVal B c (beta n) H D y m = blend B c (beta n) (sqrt (H y)) (D y) (log m) := by
    rw [gVal,(gate_full h2).1,one_mul]
  let v := V m (sqrt (H y)) (D y) (gVal B c (beta n) H D y m)
  have hex : ∀ b : ℝ, m ^ b = exp (b * log m) := fun b ↦ by
    rw [rpow_def_of_pos hm0, mul_comm]
  have hnonneg : 0 ≤ v → -ε * m ^ beta n ≤ v :=
    fun hv ↦ (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr he.le)
      (rpow_nonneg hm0.le _)).trans hv
  by_cases hD : 0 ≤ D y
  · left; apply hnonneg
    dsimp only [v]
    rw [hg, hmg]
    simp only [log_exp]
    exact strict_positive hB' hc (sqrt_nonneg _) hD _ _
  have hd := le_of_not_ge hD
  by_cases hsmall : level (beta n) (sqrt (H y)) (log m) ≤ B
  · have hest := hlow y (mem_univ y) hsmall
    have hv : v = exp (log m) * D y + exp (log m)^2 * sqrt (H y)^2/2 := by
      dsimp only [v]
      rw [hg, ← low_region hc hd hsmall, exp_log hm0]
    change (-ε)*m^beta n ≤ v ∨ ∃ a d j A l t, Match H D n a d j A l ∧ 0 ≤ t ∧
      |y-a| ≤ K*m^(-(1/(n:ℝ))) ∧ -gain d j A l t*m^beta n - K*m^(beta n-1/(n:ℝ)) ≤ v
    simp only [hv,hex]
    exact hest
  left; apply hnonneg
  have hlarge := le_of_not_ge hsmall
  have hprice : -D y ≤ scale (beta n) (log m) * sqrt (H y) * B / 2 := by
    let r := level (beta n) (sqrt (H y)) (log m)
    have hr1 : 1 ≤ r := hb.trans hlarge
    have hdomin := hr y (mem_univ y) (log m) (by linarith)
    have hdom : exp ((1-beta n)*log m)*(-D y) ≤ B/2 * r :=
      hdomin.trans (by
        have hr0 : 0 ≤ r := by linarith
        have hmul := mul_le_mul_of_nonneg_right hbig hr0
        have hle := mul_le_mul_of_nonneg_left hr1 hC.le
        nlinarith)
    apply le_of_mul_le_mul_left _ (exp_pos ((1-beta n)*log m))
    refine hdom.trans_eq ?_
    dsimp only [r,level,scale]
    have hcombine : exp ((1-beta n/2)*log m) =
        exp ((1-beta n)*log m) * exp (beta n/2*log m) := by
      rw [← exp_add]; congr 1; ring
    rw [hcombine]
    ring
  dsimp only [v]
  rw [hg,hmg]
  simp only [log_exp]
  exact high_region hB' hc hd (sqrt_nonneg _) hlarge hprice

end PrimePeriod.Crossing
