-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import PrimePeriod.CrossingPast
@[expose] public section
noncomputable section
open Set Filter Real MeasureTheory Topology
namespace PrimePeriod.Crossing

variable {H D : ℝ → ℝ} {μ T c B b m y u h : ℝ} {N : ℕ}

theorem gate_bounds (hu : 0 ≤ u) :
    gate u ∈ Icc (0:ℝ) 1 ∧ gateSlope u ∈ Icc (0:ℝ) 1 := by
  obtain ⟨h₀,_,_,h₁,h₂,_,_⟩ := clip_bounds one_pos hu
  have hcap : clip 1 u ≤ 3/2 := by
    unfold clip
    split_ifs <;> nlinarith [sq_nonneg (u-2)]
  unfold gate gateSlope
  exact ⟨⟨by positivity, by linarith⟩,by constructor <;> linarith⟩

theorem gate_complete (hu : 2 ≤ u) : gate u = 1 ∧ gateSlope u = 0 := by
  rcases hu.eq_or_lt with rfl | h
  · norm_num [gate,gateSlope,clip,clipSlope]
  · exact gate_full h

theorem slow_lower (hB : 0 < B) (hh : 0 ≤ h) (b u : ℝ) :
    -(2*B*scale b u) ≤ slow B b h u := by
  have hl : 0 ≤ level b h u := mul_nonneg (exp_pos _).le hh
  have hc := (clip_bounds hB hl).2.2.1
  rw [slow,neg_mul, mul_comm (2*B)]
  exact neg_le_neg (mul_le_mul_of_nonneg_left hc (exp_pos _).le)

private theorem weight_neg {x r w : ℝ} (hw : w ∈ Icc (0:ℝ) 1)
    (hr : 0 ≤ r) (hx : -r ≤ x) : -r ≤ w*x := by
  exact le_trans (by nlinarith [mul_le_mul_of_nonneg_right hw.2 hr] : -r ≤ w*(-r))
    (mul_le_mul_of_nonneg_left hx hw.1)

theorem log_estimate (hB : 0 < B) (hc : 0 < c) (hb : 0 ≤ b) (hb' : b ≤ 2)
    (hu : 0 ≤ u) (H D : ℝ → ℝ) (y : ℝ) :
    -(4*B*scale b u) ≤ gLog B c b H D y (exp u) ∧
    (2 ≤ u → cutoff c (D y) * logPeak (exp u) (sqrt (H y)) (max (D y) c) -
      4*B*scale b u ≤ gLog B c b H D y (exp u)) := by
  let A := 2*B*scale b u
  have hA : 0 ≤ A := by unfold A scale; positivity
  have hw := cutoff_bounds c (D y)
  have hneg : 1 - cutoff c (D y) ∈ Icc (0:ℝ) 1 := ⟨sub_nonneg.mpr hw.2,sub_le_self _ hw.1⟩
  have hpeak := peak_pos (exp_pos u) (hc.trans_le (le_max_right (D y) c)) (sqrt (H y))
  have hlog := logPeak_bounds (exp_pos u) (sqrt_nonneg (H y)) (hc.trans_le (le_max_right (D y) c))
  have hw₁ := mul_nonneg hw.1 hpeak.le
  have hw₂ := mul_nonneg hw.1 hlog.1
  have hs := weight_neg hneg hA (slow_lower hB (sqrt_nonneg (H y)) b u)
  have hs' := weight_neg hneg hA (abs_le.mp (slow_log_bound hB hb hb' (sqrt_nonneg (H y)) u)).1
  have hg := gate_bounds hu
  have hblend : -A ≤ blend B c b (sqrt (H y)) (D y) u := by unfold blend; linarith
  have hblend' : -A ≤ blendDeriv B c b (sqrt (H y)) (D y) u := by
    unfold blendDeriv; linarith
  have he : 4*B*scale b u = 2*A := by unfold A; ring
  simp only [gLog,log_exp,he]
  constructor
  · linarith [weight_neg hg.1 hA hblend', weight_neg hg.2 hA hblend]
  · intro hu'
    rw [(gate_complete hu').1,(gate_complete hu').2,zero_mul,zero_add,one_mul]
    unfold blendDeriv
    linarith

def back (μ y m s : ℝ) := log m + μ*(s-y)
def errorRate (μ B b y m s : ℝ) := μ * (4*B*scale b (back μ y m s))
def pastRate (μ B c b : ℝ) (H D : ℝ → ℝ) (y m s : ℝ) :=
  μ * gLog B c b H D s (m*exp (μ*(s-y)))

theorem error_integral (hμ : 0 < μ) (hb : 0 < b) (hB : 0 < B) (hm : 0 < m) (y : ℝ) :
    (∫ s in (y-log m/μ)..y, errorRate μ B b y m s) ≤ 8*B/b * m^(b/2) := by
  let f := fun s ↦ 8*B/b * scale b (back μ y m s)
  have hg : ∀ s, HasDerivAt f (errorRate μ B b y m s) s := by
    intro s
    have ha := ((((hasDerivAt_id' s).sub_const y).const_mul μ).const_add (log m))
    have hd := ((ha.const_mul (b/2)).exp.const_mul (8*B/b))
    convert hd using 1 <;> try rfl
    unfold errorRate scale back
    field_simp
    ring
  have hc : Continuous (errorRate μ B b y m) := by unfold errorRate scale back; fun_prop
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ ↦ hg s)
    (hc.intervalIntegrable _ _)]
  have he : f y = 8*B/b * m^(b/2) := by
    simp [f,scale,back,rpow_def_of_pos hm,mul_comm (b/2) (log m)]
  rw [he]
  exact sub_le_self _ (by unfold f scale; positivity)

theorem pastRate_cont (hB : 0 < B) (hc : 0 < c) (hH : Continuous H)
    (hD : Continuous D) (hm : 0 < m) (μ b y : ℝ) :
    Continuous (pastRate μ B c b H D y m) := by
  have hg := (g_cont hB hc b hH hD).2
  have hh := hg.comp (f := fun s : ℝ ↦ (s, log m + μ * (s-y))) (by fun_prop)
  simp only [Function.comp_def,exp_add,exp_log hm] at hh
  exact continuous_const.mul hh

theorem rate_bound (hB : 0 < B) (hc : 0 < c) (hb : 0 ≤ b) (hb' : b ≤ 2)
    (hμ : 0 < μ) (hm : 0 < m) (H D : ℝ → ℝ) (y s : ℝ)
    (hs : y - log m / μ ≤ s) :
    (0 ≤ pastRate μ B c b H D y m s + errorRate μ B b y m s) ∧
    (y - (log m - 2)/μ ≤ s → strictDensity μ c H D y m s ≤
      pastRate μ B c b H D y m s + errorRate μ B b y m s) := by
  have hu : 0 ≤ back μ y m s := by
    have hh := (le_div_iff₀ hμ).mp (show y-s ≤ log m / μ by linarith)
    unfold back; nlinarith
  have he : exp (back μ y m s) = m * exp (μ*(s-y)) := by rw [back,exp_add,exp_log hm]
  have hv := log_estimate hB hc hb hb' hu H D s
  rw [he] at hv
  constructor
  · unfold pastRate errorRate
    nlinarith [mul_le_mul_of_nonneg_left hv.1 hμ.le]
  intro hs'
  have hu' : 2 ≤ back μ y m s := by
    have hh := (le_div_iff₀ hμ).mp (show y-s ≤ (log m-2)/μ by linarith)
    unfold back; nlinarith
  unfold pastRate errorRate strictDensity
  nlinarith [mul_le_mul_of_nonneg_left (hv.2 hu') hμ.le]

theorem strict_lower (hp : Profile μ T H N) (ho : Offset T H D)
    (hB : 0 < B) (hc : 0 < c) (hb : 0 < b) (hb' : b ≤ 2)
    (y : ℝ) (hm : exp 2 ≤ m) :
    strictPast μ c H D y m - 8*B/b * m^(b/2) ≤
      ∫ s in (y-log m/μ)..y, pastRate μ B c b H D y m s := by
  let a := y - log m / μ
  let e := y - (log m-2) / μ
  have hμ := hp.mu_pos
  have h0 := (exp_pos _).trans_le hm
  have hl : 2 ≤ log m := (le_log_iff_exp_le h0).mpr hm
  have ha : a ≤ e := sub_le_sub_left
    (div_le_div_of_nonneg_right (by linarith) hμ.le) _
  have he : e ≤ y := sub_le_self _ (div_nonneg (by linarith) hμ.le)
  let r := pastRate μ B c b H D y m
  let q := errorRate μ B b y m
  have hr : Continuous r := pastRate_cont hB hc
    (continuous_iff_continuousAt.mpr (fun x ↦ (hp.analytic x).continuousAt)) ho.continuous h0 μ b y
  have hq : Continuous q := by unfold q errorRate scale back; fun_prop
  have hs := rate_bound hB hc hb.le hb' hμ h0 H D y
  have hfirst : 0 ≤ ∫ s in a..e, r s + q s :=
    intervalIntegral.integral_nonneg ha fun s h ↦ (hs s h.1).1
  have hlast : strictPast μ c H D y m ≤ ∫ s in e..y, r s + q s :=
    intervalIntegral.integral_mono_on he ((PastCopies.cont hp ho hc y h0).intervalIntegrable _ _)
      ((hr.add hq).intervalIntegrable _ _) fun s h ↦ (hs s (ha.trans h.1)).2 h.1
  have htotal := add_le_add hfirst hlast
  rw [zero_add, intervalIntegral.integral_add_adjacent_intervals (f := fun s ↦ r s + q s)
    ((hr.add hq).intervalIntegrable _ _) ((hr.add hq).intervalIntegrable _ _),
    intervalIntegral.integral_add (hr.intervalIntegrable _ _) (hq.intervalIntegrable _ _)] at htotal
  exact sub_le_iff_le_add.mpr (htotal.trans
    (add_le_add le_rfl (error_integral hμ hb hB h0 y)))

end PrimePeriod.Crossing
