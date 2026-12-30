-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Mathlib
@[expose] public section
noncomputable section
open Set Filter Topology Finset
namespace PrimePeriod

private lemma finite_positive_lower_bound (s : Finset {r : ℝ // 0 < r}) :
    ∃ a : ℝ, 0 < a ∧ ∀ b ∈ s, a ≤ b.val := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    exact ⟨1, one_pos, by simp⟩
  | @insert b s _ ih =>
    obtain ⟨a, ha, hle⟩ := ih
    refine ⟨min b.val a, lt_min b.property ha, ?_⟩
    intro c hc
    rcases Finset.mem_insert.mp hc with h | h
    · subst c
      exact min_le_left _ _
    · exact (min_le_right _ _).trans (hle c h)

private lemma phase_reduction (y : ℝ) :
    ∃ n : ℤ, y - n • (2 * Real.pi) ∈ Set.Icc (0 : ℝ) (2 * Real.pi) := by
  have hp : 0 < 2 * Real.pi := by positivity
  let n : ℤ := ⌊y / (2 * Real.pi)⌋
  have hn : (n : ℝ) ≤ y / (2 * Real.pi) := Int.floor_le _
  have hn' : y / (2 * Real.pi) < (n : ℝ) + 1 := Int.lt_floor_add_one _
  refine ⟨n, ?_⟩
  rw [zsmul_eq_mul]
  constructor
  · exact sub_nonneg.mpr ((le_div_iff₀ hp).mp hn)
  · have h := (div_lt_iff₀ hp).mp hn'
    linarith

/-- Uniformize a local radius over compact parameters and the phase circle. -/
theorem phase_uniform {J : Set ℝ} (hJ : IsCompact J) (P : ℝ → ℝ → ℝ → Prop)
    (hper : ∀ t r, Function.Periodic (fun y ↦ P t y r) (2 * Real.pi))
    (hmono : ∀ t y a b, 0 < a → a ≤ b → P t y b → P t y a)
    (hloc : ∀ t ∈ J, ∀ y : ℝ, ∃ r > 0, ∀ᶠ z : ℝ × ℝ in 𝓝 (t,y), P z.1 z.2 r) :
    ∃ r > 0, ∀ t ∈ J, ∀ y : ℝ, P t y r := by
  classical
  let U : {r : ℝ // 0 < r} → Set (ℝ × ℝ) :=
    fun r ↦ interior {z : ℝ × ℝ | P z.1 z.2 r.val}
  have hK : IsCompact (J ×ˢ Set.Icc (0 : ℝ) (2 * Real.pi)) :=
    hJ.prod isCompact_Icc
  have hcover : J ×ˢ Set.Icc (0 : ℝ) (2 * Real.pi) ⊆ ⋃ r, U r := by
    rintro ⟨t, y⟩ hz
    obtain ⟨r, hr, hloc'⟩ := hloc t hz.1 y
    refine Set.mem_iUnion.mpr ⟨⟨r, hr⟩, ?_⟩
    change (t, y) ∈ interior {z : ℝ × ℝ | P z.1 z.2 r}
    rw [mem_interior_iff_mem_nhds]
    exact hloc'
  obtain ⟨s, hs⟩ :=
    hK.elim_finite_subcover U (fun _ ↦ isOpen_interior) hcover
  obtain ⟨a, ha, hle⟩ := finite_positive_lower_bound s
  refine ⟨a, ha, ?_⟩
  intro t ht y
  obtain ⟨n, hn⟩ := phase_reduction y
  have hmem : (t, y - n • (2 * Real.pi)) ∈
      J ×ˢ Set.Icc (0 : ℝ) (2 * Real.pi) := ⟨ht, hn⟩
  obtain ⟨b, hb⟩ := Set.mem_iUnion.mp (hs hmem)
  obtain ⟨hbs, hbU⟩ := Set.mem_iUnion.mp hb
  change (t, y - n • (2 * Real.pi)) ∈
    interior {z : ℝ × ℝ | P z.1 z.2 b.val} at hbU
  have hbP : P t (y - n • (2 * Real.pi)) b.val :=
    interior_subset hbU
  have haP : P t (y - n • (2 * Real.pi)) a :=
    hmono t _ a b.val ha (hle b hbs) hbP
  have heq : P t (y - n • (2 * Real.pi) + n • (2 * Real.pi)) a =
      P t (y - n • (2 * Real.pi)) a :=
    (hper t a).zsmul n (y - n • (2 * Real.pi))
  rw [sub_add_cancel] at heq
  exact heq.mpr haP

end PrimePeriod
