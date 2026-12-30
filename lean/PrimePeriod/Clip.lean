-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Mathlib
@[expose] public section
noncomputable section
open Set Filter Topology Finset
namespace PrimePeriod

def clip (B x : ℝ) : ℝ :=
  if x ≤ B then x else if x ≤ 2*B then x - (x-B)^2 / (2*B) else 3*B/2

def clipSlope (B x : ℝ) := if x ≤ B then (1:ℝ) else if x ≤ 2*B then 2 - x/B else 0

private theorem tendsto_of_sides {x c a : ℝ} {l : Filter ℝ}
    {h : ℝ → ℝ} (hl : l ≤ 𝓝 x) (f g : ℝ → ℝ)
    (hf : x ≤ c → Tendsto f l (𝓝 a) ∧ ∀ y, y ≤ c → h y = f y)
    (hg : c ≤ x → Tendsto g l (𝓝 a) ∧ ∀ y, c ≤ y → h y = g y) :
    Tendsto h l (𝓝 a) := by
  intro s hs
  have hleft : ∀ᶠ y in l, y ≤ c → h y ∈ s := by
    rcases le_or_gt x c with hx | hx
    · obtain ⟨ht, he⟩ := hf hx
      have hm : ∀ᶠ y in l, f y ∈ s := ht hs
      filter_upwards [hm] with y hy
      intro hyc
      rw [he y hyc]
      exact hy
    · have hm : ∀ᶠ y in l, c < y := hl (Ioi_mem_nhds hx)
      filter_upwards [hm] with y hy
      intro hyc
      exact (not_le_of_gt hy hyc).elim
  have hright : ∀ᶠ y in l, c ≤ y → h y ∈ s := by
    rcases le_or_gt c x with hx | hx
    · obtain ⟨ht, he⟩ := hg hx
      have hm : ∀ᶠ y in l, g y ∈ s := ht hs
      filter_upwards [hm] with y hy
      intro hyc
      rw [he y hyc]
      exact hy
    · have hm : ∀ᶠ y in l, y < c := hl (Iio_mem_nhds hx)
      filter_upwards [hm] with y hy
      intro hyc
      exact (not_le_of_gt hy hyc).elim
  change ∀ᶠ y in l, h y ∈ s
  filter_upwards [hleft, hright] with y hy₁ hy₂
  rcases le_total y c with hy | hy
  · exact hy₁ hy
  · exact hy₂ hy

private theorem glue_clip {c : ℝ} {f g df dg : ℝ → ℝ}
    (hf : ∀ x, HasDerivAt f (df x) x ∧ ContinuousAt df x)
    (hg : ∀ x, HasDerivAt g (dg x) x ∧ ContinuousAt dg x)
    (hval : f c = g c) (hder : df c = dg c) (x : ℝ) :
    HasDerivAt (fun y => if y ≤ c then f y else g y)
      (if x ≤ c then df x else dg x) x ∧
    ContinuousAt (fun y => if y ≤ c then df y else dg y) x := by
  let F : ℝ → ℝ := fun y => if y ≤ c then f y else g y
  let D : ℝ → ℝ := fun y => if y ≤ c then df y else dg y
  have hfl : ∀ y, y ≤ c → F y = f y := by
    intro y hy
    exact if_pos hy
  have hfr : ∀ y, c ≤ y → F y = g y := by
    intro y hy
    rcases hy.eq_or_lt with he | ht
    · subst y
      exact (hfl c le_rfl).trans hval
    · exact if_neg (not_le_of_gt ht)
  have hdl : ∀ y, y ≤ c → D y = df y := by
    intro y hy
    exact if_pos hy
  have hdr : ∀ y, c ≤ y → D y = dg y := by
    intro y hy
    rcases hy.eq_or_lt with he | ht
    · subst y
      exact (hdl c le_rfl).trans hder
    · exact if_neg (not_le_of_gt ht)
  change HasDerivAt F (D x) x ∧ ContinuousAt D x
  constructor
  · rw [hasDerivAt_iff_tendsto_slope]
    apply tendsto_of_sides (x := x) (c := c) nhdsWithin_le_nhds
      (slope f x) (slope g x)
    · intro hx
      constructor
      · rw [hdl x hx]
        exact hasDerivAt_iff_tendsto_slope.mp (hf x).1
      · intro y hy
        simp only [slope, hfl x hx, hfl y hy]
    · intro hx
      constructor
      · rw [hdr x hx]
        exact hasDerivAt_iff_tendsto_slope.mp (hg x).1
      · intro y hy
        simp only [slope, hfr x hx, hfr y hy]
  · change Tendsto D (𝓝 x) (𝓝 (D x))
    apply tendsto_of_sides (x := x) (c := c) le_rfl df dg
    · intro hx
      rw [hdl x hx]
      exact ⟨(hf x).2, hdl⟩
    · intro hx
      rw [hdr x hx]
      exact ⟨(hg x).2, hdr⟩

theorem clip_differentiable {B : ℝ} (hB : 0 < B) (x : ℝ) :
    HasDerivAt (clip B) (clipSlope B x) x ∧ ContinuousAt (clipSlope B) x := by
  let p : ℝ → ℝ := fun y => y - (y - B)^2 / (2 * B)
  let q : ℝ → ℝ := fun y => 2 - y / B
  have hp : ∀ y, HasDerivAt p (q y) y ∧ ContinuousAt q y := by
    intro y
    constructor
    · have hid : HasDerivAt (fun t : ℝ => t) 1 y := hasDerivAt_id y
      have hd := hid.sub (((hid.sub_const B).pow 2).div_const (2 * B))
      dsimp [p, q]
      convert hd using 1 <;> norm_num <;> field_simp [hB.ne'] <;> ring
    · dsimp [q]
      exact (continuous_const.sub (continuous_id.div_const B)).continuousAt
  let r : ℝ → ℝ := fun y => if y ≤ 2 * B then p y else 3 * B / 2
  let s : ℝ → ℝ := fun y => if y ≤ 2 * B then q y else 0
  have hr : ∀ y, HasDerivAt r (s y) y ∧ ContinuousAt s y := by
    intro y
    apply glue_clip (c := 2 * B) (f := p) (df := q)
      (g := fun _ => 3 * B / 2) (dg := fun _ => 0) hp
    · intro t
      exact ⟨hasDerivAt_const t _, continuousAt_const⟩
    · dsimp [p]
      field_simp [hB.ne'] <;> ring
    · dsimp [q]
      field_simp [hB.ne'] <;> ring
  have hB2 : B ≤ 2 * B := by linarith
  apply glue_clip (c := B) (f := fun y => y) (df := fun _ => 1)
    (g := r) (dg := s)
  · intro y
    exact ⟨hasDerivAt_id y, continuousAt_const⟩
  · exact hr
  · simp [r, p, hB2]
  · simp [s, q, hB2, hB.ne'] <;> norm_num

theorem clip_bounds {B x : ℝ} (hB : 0 < B) (hx : 0 ≤ x) :
    0 ≤ clip B x ∧ clip B x ≤ x ∧ clip B x ≤ 2*B ∧
    0 ≤ clipSlope B x ∧ clipSlope B x ≤ 1 ∧ x * clipSlope B x ≤ 2*B ∧
    (B ≤ x → B ≤ clip B x) := by
  by_cases h₁ : x ≤ B
  · simp only [clip, clipSlope, if_pos h₁]
    exact ⟨hx, le_rfl, by linarith, by norm_num, le_rfl,
      by linarith, fun h => h⟩
  have hlt : B < x := lt_of_not_ge h₁
  by_cases h₂ : x ≤ 2 * B
  · simp only [clip, clipSlope, if_neg h₁, if_pos h₂]
    have hpos : 0 < 2 * B := by positivity
    have hsub : 0 ≤ (x - B)^2 / (2 * B) :=
      div_nonneg (sq_nonneg _) hpos.le
    have hsub' : (x - B)^2 / (2 * B) ≤ x - B := by
      apply (div_le_iff₀ hpos).2
      have hm := mul_nonneg (sub_nonneg.mpr hlt.le)
        (show 0 ≤ 2 * B - (x - B) by linarith)
      nlinarith
    have hu : x - (x - B)^2 / (2 * B) ≤ x :=
      sub_le_self _ hsub
    have hl : B ≤ x - (x - B)^2 / (2 * B) := by linarith
    have hs₀ : 0 ≤ 2 - x / B :=
      sub_nonneg.mpr ((div_le_iff₀ hB).2 h₂)
    have hs₁ : 2 - x / B ≤ 1 := by
      have hq : 1 ≤ x / B := (le_div_iff₀ hB).2 (by linarith)
      linarith
    have hm : x * (2 - x / B) ≤ 2 * B := by
      calc
        x * (2 - x / B) ≤ x * 1 := mul_le_mul_of_nonneg_left hs₁ hx
        _ = x := mul_one x
        _ ≤ 2 * B := h₂
    exact ⟨hB.le.trans hl, hu, hu.trans h₂, hs₀, hs₁, hm, fun _ => hl⟩
  · simp only [clip, clipSlope, if_neg h₁, if_neg h₂]
    have hgt : 2 * B < x := lt_of_not_ge h₂
    exact ⟨by linarith, by linarith, by linarith, le_rfl,
      by norm_num, by linarith, fun _ => by linarith⟩

end PrimePeriod
