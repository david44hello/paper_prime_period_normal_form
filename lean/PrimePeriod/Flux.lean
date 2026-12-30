-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import PrimePeriod.Crossing
public import PrimePeriod.Clip
@[expose] public section
noncomputable section
open Set Filter Real Topology

namespace PrimePeriod.Crossing

/-- The clipping is at the scale m^(b/2). Work at log-amplitude u. -/
def scale (b u : ℝ) := exp (b / 2 * u)
def level (b h u : ℝ) := exp ((1-b/2)*u) * h
def slow (B b h u : ℝ) := -scale b u * clip B (level b h u)
def slowDeriv (B b h u : ℝ) :=
  -scale b u * (b/2 * clip B (level b h u) +
    (1-b/2) * (level b h u * clipSlope B (level b h u)))

def cutoff (c d : ℝ) := max 0 (min 1 (d/c - 1))

def blend (B c b h d u : ℝ) :=
  cutoff c d * peak (exp u) h (max d c) + (1-cutoff c d) * slow B b h u

def blendDeriv (B c b h d u : ℝ) :=
  cutoff c d * logPeak (exp u) h (max d c) + (1-cutoff c d) * slowDeriv B b h u

def gate (u : ℝ) := 2/3 * clip 1 u
def gateSlope (u : ℝ) := 2/3 * clipSlope 1 u

theorem gate_full {u : ℝ} (hu : 2 < u) : gate u = 1 ∧ gateSlope u = 0 := by
  have h1 : ¬ u ≤ 1 := by linarith
  have h2 : ¬ u ≤ 2*1 := by linarith
  simp [gate,gateSlope,clip,clipSlope,h1,h2,hu.not_ge]
  <;> norm_num

theorem cutoff_bounds (c d : ℝ) : cutoff c d ∈ Icc (0:ℝ) 1 :=
  ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩

theorem cutoff_zero {d c : ℝ} (hc : 0 < c) (h : d ≤ c) : cutoff c d = 0 := by
  have he := (div_le_one hc).mpr h
  exact max_eq_left ((min_le_right _ _).trans (sub_nonpos.mpr he))

theorem cutoff_full {d c : ℝ} (hc : 0 < c) (h : 2*c ≤ d) : cutoff c d = 1 := by
  have he := (le_div_iff₀ hc).mpr h
  unfold cutoff
  rw [min_eq_left (by linarith : 1 ≤ d/c-1), max_eq_right zero_le_one]

theorem scale_level (b h u : ℝ) : scale b u * level b h u = exp u * h := by
  rw [scale, level, ← mul_assoc, ← Real.exp_add]
  congr 2
  ring

theorem slow_differentiable {B : ℝ} (hB : 0 < B) (b h u : ℝ) :
    HasDerivAt (slow B b h) (slowDeriv B b h u) u := by
  have hs : HasDerivAt (scale b) (scale b u * (b/2)) u := by
    unfold scale
    simpa using ((hasDerivAt_id' u).const_mul (b/2)).exp
  have hl : HasDerivAt (level b h) ((1-b/2)*level b h u) u := by
    convert (((hasDerivAt_id' u).const_mul (1-b/2)).exp.mul_const h) using 1 <;> try rfl
    unfold level
    ring
  have he := hs.neg.mul ((clip_differentiable hB _).1.comp u hl)
  convert he using 1 <;> try rfl
  unfold slowDeriv
  simp only [Function.comp_apply, Pi.neg_apply]
  ring

theorem blend_differentiable {B c : ℝ} (hB : 0 < B) (hc : 0 < c) (b h d u : ℝ) :
    HasDerivAt (blend B c b h d) (blendDeriv B c b h d u) u := by
  have hp := (hasDerivAt_peak (exp_pos u) (hc.trans_le (le_max_right d c)) h).comp u
    (Real.hasDerivAt_exp u)
  rw [div_mul_cancel₀ _ (exp_pos u).ne'] at hp
  exact (hp.const_mul _).add ((slow_differentiable hB b h u).const_mul _)

theorem slow_bounds {B : ℝ} (hB : 0 < B) {h : ℝ} (hh : 0 ≤ h) (b u : ℝ) :
    -(exp u)*h ≤ slow B b h u ∧ slow B b h u ≤ 0 := by
  have hl : 0 ≤ level b h u := mul_nonneg (exp_pos _).le hh
  have hc := clip_bounds hB hl
  have hs : 0 ≤ scale b u := (exp_pos _).le
  rw [slow, neg_mul, ← scale_level,neg_mul]
  exact ⟨neg_le_neg (mul_le_mul_of_nonneg_left hc.2.1 hs),
    neg_nonpos.mpr (mul_nonneg hs hc.1)⟩

theorem strict_positive {B c : ℝ} (hB : 0 < B) (hc : 0 < c)
    {h d : ℝ} (hh : 0 ≤ h) (hd : 0 ≤ d) (b u : ℝ) :
    0 ≤ V (exp u) h d (blend B c b h d u) := by
  obtain ⟨hl,hu⟩ := slow_bounds hB hh b u
  by_cases hd' : c ≤ d
  · unfold blend
    rw [max_eq_left hd']
    exact strict_blend (exp_pos _) hh (hc.trans_le hd') (cutoff_bounds _ _) hl hu
  · rw [neg_mul] at hl
    simp only [blend,cutoff_zero hc (le_of_not_ge hd'),zero_mul,one_mul,sub_zero,zero_add]
    unfold V
    nlinarith [mul_nonneg (exp_pos u).le hd,
      mul_nonpos_of_nonneg_of_nonpos (mul_nonneg (exp_pos u).le hh) hu,
      mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hl) hu]

theorem low_region {B c : ℝ} (hc : 0 < c) {h d b u : ℝ}
    (hd : d ≤ 0) (hl : level b h u ≤ B) :
    V (exp u) h d (blend B c b h d u) = exp u * d + exp u ^ 2 * h ^ 2 / 2 := by
  have he : clip B (level b h u) = level b h u := by simp [clip, hl]
  simp only [blend, cutoff_zero hc (hd.trans hc.le),zero_mul,sub_zero,one_mul,zero_add,
    slow,he,neg_mul,scale_level]
  simpa only [neg_mul] using slow_gain (exp u) h d

theorem high_region {B c : ℝ} (hB : 0 < B) (hc : 0 < c)
    {h d b u : ℝ} (hd : d ≤ 0) (hh : 0 ≤ h) (hl : B ≤ level b h u)
    (hprice : -d ≤ scale b u * h * B / 2) :
    0 ≤ V (exp u) h d (blend B c b h d u) := by
  have hs : 0 ≤ scale b u := (exp_pos _).le
  have hcl := clip_bounds hB (hB.le.trans hl)
  have hh' := mul_le_mul_of_nonneg_left hcl.2.1 hs
  rw [scale_level] at hh'
  have hv := clipped_gain (D := d) hs (hcl.2.2.2.2.2.2 hl) hB.le hh'
  simp only [blend,cutoff_zero hc (hd.trans hc.le),zero_mul,sub_zero,one_mul,zero_add,slow]
  exact le_trans (by nlinarith [mul_le_mul_of_nonneg_left hprice (exp_pos u).le]) hv

theorem slow_log_bound {B b h : ℝ} (hB : 0 < B) (hb : 0 ≤ b) (hb' : b ≤ 2)
    (hh : 0 ≤ h) (u : ℝ) :
    |slowDeriv B b h u| ≤ 2*B * scale b u := by
  have hl : 0 ≤ level b h u := mul_nonneg (exp_pos _).le hh
  obtain ⟨hc,_,hc',hs,_,hl',_⟩ := clip_bounds hB hl
  have hp : 0 ≤ b/2 := by positivity
  have hq : 0 ≤ 1-b/2 := by linarith
  have hr := mul_nonneg hl hs
  have hpos : 0 < scale b u := exp_pos _
  rw [slowDeriv, abs_mul, abs_neg, abs_of_pos hpos, abs_of_nonneg
    (add_nonneg (mul_nonneg hp hc) (mul_nonneg hq hr)), mul_comm (2*B)]
  apply mul_le_mul_of_nonneg_left _ hpos.le
  nlinarith [mul_le_mul_of_nonneg_left hc' hp, mul_le_mul_of_nonneg_left hl' hq]

def gVal (B c b : ℝ) (H D : ℝ → ℝ) (y m : ℝ) :=
  gate (log m) * blend B c b (sqrt (H y)) (D y) (log m)

def gLog (B c b : ℝ) (H D : ℝ → ℝ) (y m : ℝ) :=
  gateSlope (log m) * blend B c b (sqrt (H y)) (D y) (log m) +
    gate (log m) * blendDeriv B c b (sqrt (H y)) (D y) (log m)

theorem g_deriv {B c : ℝ} (hB : 0 < B) (hc : 0 < c) (b : ℝ)
    (H D : ℝ → ℝ) (y u : ℝ) :
    HasDerivAt (fun z ↦ gVal B c b H D y (exp z)) (gLog B c b H D y (exp u)) u := by
  simp only [gVal,gLog, Real.log_exp]
  exact (((clip_differentiable one_pos u).1.const_mul (2/3)).mul
    (blend_differentiable hB hc _ _ _ _))

theorem g_cont {B c : ℝ} (hB : 0 < B) (hc : 0 < c) (b : ℝ)
    {H D : ℝ → ℝ} (hH : Continuous H) (hD : Continuous D) :
    Continuous (fun v : ℝ × ℝ ↦ gVal B c b H D v.1 (exp v.2)) ∧
    Continuous (fun v : ℝ × ℝ ↦ gLog B c b H D v.1 (exp v.2)) := by
  have hclip (a : ℝ) (ha : 0 < a) : Continuous (clip a) :=
    continuous_iff_continuousAt.mpr fun x ↦ (clip_differentiable ha x).1.continuousAt
  have hslope (a : ℝ) (ha : 0 < a) : Continuous (clipSlope a) :=
    continuous_iff_continuousAt.mpr fun x ↦ (clip_differentiable ha x).2
  have hg : Continuous gate := continuous_const.mul (hclip 1 one_pos)
  have hg' : Continuous gateSlope := continuous_const.mul (hslope 1 one_pos)
  have hh : Continuous (fun v : ℝ × ℝ ↦ sqrt (H v.1)) := (hH.comp continuous_fst).sqrt
  have hq : Continuous (fun v : ℝ × ℝ ↦ q (exp v.2) (sqrt (H v.1)) (max (D v.1) c)) := by
    unfold q; fun_prop
  have hp : Continuous (fun v : ℝ × ℝ ↦ peak (exp v.2) (sqrt (H v.1)) (max (D v.1) c)) :=
    hq.sub (continuous_snd.rexp.mul hh)
  have hl : Continuous (fun v : ℝ × ℝ ↦ logPeak (exp v.2) (sqrt (H v.1)) (max (D v.1) c)) :=
    (hp.pow 2).div (continuous_const.mul hq)
      fun v ↦ mul_ne_zero (by norm_num) (q_pos (exp_pos _) (hc.trans_le (le_max_right _ _)) _).ne'
  have hχ : Continuous (fun v : ℝ × ℝ ↦ cutoff c (D v.1)) := by
    unfold cutoff; fun_prop
  have hct := hclip B hB
  have hst := hslope B hB
  simp only [gVal,gLog,log_exp]
  constructor <;> unfold blend <;> simp only [blendDeriv, slow, slowDeriv, scale, level]
  all_goals fun_prop

end PrimePeriod.Crossing
