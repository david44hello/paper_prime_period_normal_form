-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Mathlib
public import PrimePeriod.ConvergeScalar

@[expose] public section
noncomputable section

namespace PrimePeriod.Converge
open Set Metric Filter Topology
open scoped NNReal


/-! A canonical scalar implicit germ. Choosing the root closest to zero
identifies all local implicit branches on their mutual domains near the
zero section. The choice away from that section has no analytic role. -/

def nearest (F : ℝ → ℝ) : ℝ := by
  classical
  exact if h : ∃ x, F x = 0 ∧ ∀ y, F y = 0 → x = y ∨ |x| < |y|
    then h.choose else 0

lemma nearest_eq {F : ℝ → ℝ} {x : ℝ} (hx : F x = 0)
    (h : ∀ y, F y = 0 → x = y ∨ |x| < |y|) : nearest F = x := by
  have he : ∃ x, F x = 0 ∧ ∀ y, F y = 0 → x = y ∨ |x| < |y| := ⟨x,hx,h⟩
  rw [nearest, dite_eq_left he]
  rcases he.choose_spec.2 x hx with hh|hh
  · exact hh
  exact ((h _ he.choose_spec.1).resolve_right (not_lt.mpr hh.le)).symm

lemma nearest_zero {F : ℝ → ℝ} (h : F 0 = 0) : nearest F = 0 := by
  apply nearest_eq h
  intro y _
  by_cases hy : y = 0
  · exact .inl hy.symm
  exact .inr (by simpa using abs_pos.mpr hy)

lemma analytic_nearest {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {F : E × ℝ → ℝ} {x : E} (ha : AnalyticAt ℝ F (x,0))
    (h0 : F (x,0) = 0) (hd : deriv (fun d => F (x,d)) 0 ≠ 0) :
    AnalyticAt ℝ (fun z => nearest (fun d => F (z,d))) x ∧
    ∀ᶠ z in 𝓝 x, F (z,nearest (fun d => F (z,d))) = 0 := by
  obtain ⟨U,V,g,ho,hx,hv,hz,hg,hag,hgv,he⟩ :=
    ha.exists_analyticOnNhd_implicit_scalar h0 hd
  obtain ⟨r,hr,hs⟩ := Metric.isOpen_iff.mp hv 0 hz
  have eq : (fun z => nearest (fun d => F (z,d))) =ᶠ[𝓝 x] g := by
    have hc := (hag x hx).continuousAt
    filter_upwards [ho.mem_nhds hx, hc.preimage_mem_nhds
      (show ball 0 r ∈ 𝓝 (g x) by rw [hg]; exact ball_mem_nhds _ hr)] with z hu hsmall
    refine nearest_eq ((he z hu _ (hgv z hu)).mpr rfl) ?_
    intro d h
    by_cases hd : |d| < r
    · exact .inl ((he z hu d (hs (mem_ball_zero_iff.mpr hd))).mp h).symm
    exact .inr ((mem_ball_zero_iff.mp (show g z ∈ ball 0 r from hsmall)).trans_le (le_of_not_gt hd))
  refine ⟨(analyticAt_congr eq).mpr (hag x hx), ?_⟩
  filter_upwards [eq, ho.mem_nhds hx] with z hz' hu
  rw [hz']
  exact (he z hu _ (hgv z hu)).mpr rfl

def circleFix (H : ℝ → ℝ) : ℝ → ℝ := by
  classical
  exact if Function.Periodic H period then H else 0

lemma circleFix_periodic (H : ℝ → ℝ) : Function.Periodic (circleFix H) period := by
  unfold circleFix
  split_ifs with h
  · exact h
  exact fun _ => rfl

lemma circleFix_of_periodic {H : ℝ → ℝ} (h : Function.Periodic H period) :
    circleFix H = H := by rw [circleFix, ite_eq_left h]

/-- Compactness uniformizes a local identity in the input variables. -/
lemma uniform_circle {E : Type*} [TopologicalSpace E] [Zero E]
    {P : ℝ × E → Prop} (h : ∀ y, ∀ᶠ q in 𝓝 (y,(0:E)), P q) :
    ∀ᶠ z in 𝓝 (0:E), ∀ y ∈ Icc 0 period, P (y,z) := by
  have hs : Icc 0 period ×ˢ ({0} : Set E) ⊆ interior {q | P q} := by
    rintro ⟨y,z⟩ ⟨_,hz⟩
    change z = 0 at hz
    subst z
    exact mem_interior_iff_mem_nhds.mpr (h y)
  obtain ⟨_,V,_,hV,hK,h₀,hKV⟩ :=
    generalized_tube_lemma isCompact_Icc isCompact_singleton isOpen_interior hs
  filter_upwards [hV.mem_nhds (h₀ (mem_singleton _))] with z hz y hy
  exact interior_subset (hKV (show (y,z) ∈ _ from ⟨hK hy,hz⟩))

lemma uniform_periodic {E : Type*} [TopologicalSpace E] [Zero E]
    {P : ℝ × E → Prop} (h : ∀ y, ∀ᶠ q in 𝓝 (y,(0:E)), P q)
    (hp : ∀ z, Function.Periodic (fun y => P (y,z)) period) :
    ∀ᶠ z in 𝓝 (0:E), ∀ y, P (y,z) := by
  filter_upwards [uniform_circle h] with z hz y
  obtain ⟨k,hk,_⟩ := existsUnique_sub_zsmul_mem_Ico periodPositive.out y 0
  rw [zero_add] at hk
  exact ((hp z).sub_zsmul_eq k (x := y)) ▸ hz _ (Ico_subset_Icc_self hk)

end PrimePeriod.Converge
