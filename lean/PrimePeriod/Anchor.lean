-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import PrimePeriod.Regular
public import PrimePeriod.Uniform
public import PrimePeriod.Implicit
@[expose] public section
noncomputable section
open Set Filter Topology
namespace PrimePeriod
variable {L : Edge} {μ R : ℝ} {U : Set ℝ}

theorem change_periodic (C : Chart L μ U R) {t : ℝ} (ht : t ∈ U) (s : ℝ) :
    Function.Periodic (fun y ↦ change C.a μ y t s) (2 * Real.pi) := by
  intro y
  funext b
  dsimp only [change]
  rw [add_right_comm y (2*Real.pi) b]
  exact congrArg (b + ·) ((C.periodic t ht (amp μ s b)).1 (y+b))

theorem change_zero (C : Chart L μ U R) {t : ℝ} (ht : t ∈ U) (y : ℝ) :
    change C.a μ y t 0 = id := by
  funext b
  simp [change, amp, (C.zero t ht (y + b)).1]

def Good (C : Chart L μ U R) (t s b : ℝ) :=
  t ∈ U ∧ |amp μ s b| < R ∧ ∀ y, deriv (change C.a μ y t s) b ≠ 0

theorem good_near (C : Chart L μ U R) {t : ℝ} (hU : U ∈ 𝓝 t) :
    ∀ᶠ x : ℝ × ℝ × ℝ in 𝓝 (t,0,0), Good C x.1 x.2.1 x.2.2 := by
  let T := 2 * Real.pi
  let S : Set (ℝ × ℝ × ℝ × ℝ) :=
    {x | deriv (change C.a μ x.1 x.2.1 x.2.2.1) x.2.2.2 ≠ 0}
  have hmem : S ∈ 𝓝ˢ (Icc 0 T) ×ˢ 𝓝 (t,0,0) := by
    apply isCompact_Icc.mem_nhdsSet_prod_of_forall
    intro y _
    rw [← nhds_prod_eq]
    let f := fun x : ℝ × ℝ × ℝ × ℝ ↦ ((x.1, x.2.1, x.2.2.1), x.2.2.2)
    have hf : Continuous f := by unfold f; fun_prop
    exact (hf.tendsto (y,t,0,0)).eventually
      (change_regular_near C (mem_of_mem_nhds hU) y)
  obtain ⟨V,hV,B,hB,hVB⟩ := Filter.mem_prod_iff.mp hmem
  have hcont : Continuous (fun x : ℝ × ℝ × ℝ ↦ |amp μ x.2.1 x.2.2|) := by
    unfold amp; fun_prop
  have hr : |amp μ 0 0| < R := by simpa [amp] using C.pos
  filter_upwards [hB, (continuous_fst.tendsto (t,((0,0) : ℝ × ℝ))) hU,
    (hcont.tendsto (t,0,0)) (gt_mem_nhds hr)] with x hx ht hxR
  refine ⟨ht, hxR, ?_⟩
  intro y
  have hT : 0 < T := by unfold T; positivity
  let n := ⌊y/T⌋
  have hn : y - n • T ∈ Icc 0 T := by
    rw [zsmul_eq_mul]
    exact ⟨sub_nonneg.mpr ((le_div_iff₀ hT).mp (Int.floor_le _)),
      by have hh := (div_lt_iff₀ hT).mp (Int.lt_floor_add_one (y/T)); dsimp [n]; linarith⟩
  have h := hVB (show (y - n • T, x) ∈ V ×ˢ B from ⟨subset_of_mem_nhdsSet hV hn,hx⟩)
  change deriv (change C.a μ (y - n • T) x.1 x.2.1) x.2.2 ≠ 0 at h
  have hper : change C.a μ (y - n • T) x.1 x.2.1 = change C.a μ y x.1 x.2.1 :=
    ((change_periodic C ht x.2.1).zsmul n).sub_eq y
  rw [hper] at h
  exact h

def HasAnchor (L : Edge) (μ t y r : ℝ) : Prop :=
  ∃ (U : Set ℝ) (R : ℝ) (C : Chart L μ U R) (b : ℝ → ℝ), t ∈ U ∧ b 0 = 0 ∧
    ∀ s, |s| < r → AnalyticAt ℝ b s ∧ change C.a μ y t s (b s) = 0 ∧ Good C t s (b s)

theorem hasAnchor_periodic (L : Edge) (μ t r : ℝ) :
    Function.Periodic (fun y ↦ HasAnchor L μ t y r) (2 * Real.pi) := by
  intro y
  apply propext
  constructor <;> rintro ⟨V,D,C,b,ht,hb,h⟩ <;>
    refine ⟨V,D,C,b,ht,hb,fun s hs ↦ ?_⟩
  · have hh := h s hs
    rw [show change C.a μ (y+2*Real.pi) t s = change C.a μ y t s from change_periodic C ht s y] at hh
    exact hh
  · rw [show change C.a μ (y+2*Real.pi) t s = change C.a μ y t s from change_periodic C ht s y]
    exact h s hs

theorem anchor_local (C : Chart L μ U R) {t : ℝ} (hU : U ∈ 𝓝 t) (y : ℝ) :
    ∃ r > 0, ∀ᶠ z : ℝ × ℝ in 𝓝 (t,y), HasAnchor L μ z.1 z.2 r := by
  let f := fun p : ((ℝ × ℝ) × ℝ) × ℝ ↦ change C.a μ p.1.1.2 p.1.1.1 p.1.2 p.2
  let x : (ℝ × ℝ) × ℝ := ((t,y),0)
  have ht := mem_of_mem_nhds hU
  have hzero : ∀ z : ℝ × ℝ, z.1 ∈ U → ∀ b, f ((z,0),b) = b := by
    intro z hz b
    simp [f, change_zero C hz]
  have hf : AnalyticAt ℝ f (x,0) := by
    have h1 : AnalyticAt ℝ (fun p : ((ℝ × ℝ) × ℝ) × ℝ ↦ p.1.1) (x,0) :=
      analyticAt_fst.comp analyticAt_fst
    exact change_analytic C (analyticAt_snd.comp h1) (analyticAt_fst.comp h1)
      (analyticAt_snd.comp analyticAt_fst) analyticAt_snd ht (by simpa [x,amp] using C.pos)
  have hd : deriv (fun b ↦ f (x,b)) 0 ≠ 0 := by
    change deriv (change C.a μ y t 0) 0 ≠ 0
    simp [change_zero C ht]
  obtain ⟨A,B,g,hA,hx,hB,h0,hg,hga,hgB,hu⟩ :=
    hf.exists_analyticOnNhd_implicit_scalar (hzero (t,y) ht 0) hd
  have hgood : ∀ᶠ z : (ℝ × ℝ) × ℝ in 𝓝 x, Good C z.1.1 z.2 (g z) := by
    have hc : ContinuousAt (fun z : (ℝ × ℝ) × ℝ ↦ (z.1.1,z.2,g z)) x :=
      (continuousAt_fst.fst).prodMk (continuousAt_snd.prodMk (hga x hx).continuousAt)
    have hm : Tendsto (fun z : (ℝ × ℝ) × ℝ ↦ (z.1.1,z.2,g z)) (𝓝 x) (𝓝 (t,0,0)) := by
      simpa only [ContinuousAt, hg, x] using hc
    exact hm.eventually (good_near C hU)
  have hnear : ∀ᶠ z : (ℝ × ℝ) × ℝ in 𝓝 x, z ∈ A ∧ Good C z.1.1 z.2 (g z) :=
    (eventually_mem_set.mpr (hA.mem_nhds hx)).and hgood
  obtain ⟨V,hV,D,hD,hsub⟩ := mem_nhds_prod_iff.mp hnear
  obtain ⟨r,hr,hball⟩ := Metric.mem_nhds_iff.mp hD
  refine ⟨r,hr,?_⟩
  filter_upwards [hV] with z hz
  have h0D : (0 : ℝ) ∈ D := mem_of_mem_nhds hD
  have hbase := hsub (show (z,(0:ℝ)) ∈ V ×ˢ D from ⟨hz,h0D⟩)
  have hzU : z.1 ∈ U := hbase.2.1
  refine ⟨U,R,C,fun s ↦ g (z,s),hzU,
    ((hu (z,0) hbase.1 0 h0).mp (hzero z hzU 0)).symm, ?_⟩
  intro s hs
  have hsD : s ∈ D := hball (by simpa [Metric.mem_ball, Real.dist_eq] using hs)
  have hh := hsub (show (z,s) ∈ V ×ˢ D from ⟨hz,hsD⟩)
  exact ⟨(hga (z,s) hh.1).curry_right, (hu (z,s) hh.1 (g (z,s))
    (hgB _ hh.1)).mpr rfl, hh.2⟩

end PrimePeriod
