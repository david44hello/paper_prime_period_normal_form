-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Mathlib
public import PrimePeriod.ConvergeInverse

@[expose] public section
noncomputable section

namespace PrimePeriod.Converge
open Set Metric Filter Topology
open scoped NNReal


open scoped ComplexConjugate

/-! A replacement for the logarithmic mean argument. For any disk, a polynomial
takes the value -R² at its center and has modulus 2 R |Im z| on its circle.
This works even when the circle meets the real axis. -/

def shield (t : ℂ) (R : ℝ) (z : ℂ) := (z - t) * (z - conj t) - (R : ℂ)^2

lemma shield_circle {t z : ℂ} {R : ℝ} (hz : z ∈ sphere t R) :
    ‖shield t R z‖ = R * (2 * |z.im|) := by
  have he := Complex.mul_conj' (z - t)
  rw [mem_sphere_iff_norm.mp hz, map_sub] at he
  have hi : z - conj z = 2 * (z.im : ℂ) * Complex.I := by
    apply Complex.ext <;> simp; ring
  rw [shield, ← he, ← mul_sub, show z - conj t - (conj z - conj t) = z - conj z by ring,
    norm_mul, mem_sphere_iff_norm.mp hz, hi]
  simp

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
variable {U K : Set ℂ} {t : ℂ} {R C : ℝ}

/-- Remove a power loss at the real axis, in the Banach norm directly. -/
theorem remove_loss (hR : 0 < R) (hR' : R ≤ 1) (ht : closedBall t R ⊆ U)
    (hC : 0 ≤ C) {n : ℕ} (hn : n ≠ 0) {f : ℂ → E} (hf : DifferentiableOn ℂ f U)
    (hb : ∀ z ∈ U, z.im ≠ 0 → delta z ^ n * ‖f z‖ ≤ C) :
    ‖f t‖ ≤ (4 / R)^n * C := by
  have hlarge : 1 ≤ (4 / R)^n := one_le_pow₀ ((one_le_div hR).mpr (by linarith))
  by_cases h : 1 ≤ |t.im|
  · have h₀ := hb t (ht (mem_closedBall_self hR.le)) (abs_pos.mp (zero_lt_one.trans_le h))
    rw [delta, min_eq_left h, one_pow, one_mul] at h₀
    exact h₀.trans (le_mul_of_one_le_left hC hlarge)
  let g := fun z => shield t R z ^ n • f z
  have hg : DiffContOnCl ℂ g (ball t R) := by
    have hs : Differentiable ℂ (shield t R) := by unfold shield; fun_prop
    exact (hs.pow n).diffContOnCl.smul (hf.diffContOnCl_ball ht)
  have hbound (z : ℂ) (hz : z ∈ frontier (ball t R)) :
      ‖g z‖ ≤ (4 * R)^n * C := by
    rw [frontier_ball t hR.ne'] at hz
    have hzi : |z.im| ≤ 2 * delta z := by
      have hm := Complex.abs_im_le_norm (z - t)
      rw [Complex.sub_im, mem_sphere_iff_norm.mp hz] at hm
      unfold delta
      rcases le_total 1 |z.im| with h'|h'
      · rw [min_eq_left h']
        linarith [abs_sub_abs_le_abs_sub z.im t.im]
      rw [min_eq_right h']
      linarith [abs_nonneg z.im]
    have hd : 0 ≤ delta z := le_min zero_le_one (abs_nonneg _)
    have hb' : delta z ^ n * ‖f z‖ ≤ C := by
      by_cases hzero : z.im = 0
      · simpa [delta, hzero, zero_pow hn] using hC
      exact hb z (ht (sphere_subset_closedBall hz)) hzero
    dsimp [g]
    rw [norm_smul, norm_pow, shield_circle hz]
    calc
      _ ≤ (4 * R * delta z)^n * ‖f z‖ := by
        gcongr ?_ ^ n * _
        nlinarith
      _ = (4 * R)^n * (delta z ^ n * ‖f z‖) := by rw [mul_pow, mul_assoc]
      _ ≤ _ := mul_le_mul_of_nonneg_left hb' (by positivity)
  have ht' := Complex.norm_le_of_forall_mem_frontier_norm_le isBounded_ball hg hbound
    (subset_closure (mem_ball_self hR))
  have he : ‖shield t R t‖ = R ^ 2 := by
    simp [shield, norm_pow, abs_of_pos hR]
  change ‖shield t R t ^ n • f t‖ ≤ _ at ht'
  rw [norm_smul, norm_pow, he] at ht'
  apply le_of_mul_le_mul_left _ (show 0 < (R ^ 2)^n by positivity)
  rw [← mul_assoc, ← mul_pow, show R ^ 2 * (4 / R) = 4 * R by field_simp]
  exact ht'

/-- Uniform exponential estimate on any compact subset of the common domain. -/
theorem compact_bounds (hU : IsOpen U) (hK : IsCompact K) (hKU : K ⊆ U)
    {w : ℕ → ℂ → E} (hw : ∀ j, DifferentiableOn ℂ (w j) U)
    {A D : ℝ} (hA : 0 < A) (hD : 0 < D)
    (hb : ∀ j t, t ∈ U → t.im ≠ 0 → ‖w j t‖ ≤ A * (D / delta t ^ 4)^j) :
    ∃ C₃ C₄ : ℝ, 0 < C₃ ∧ 0 < C₄ ∧ ∀ j t, t ∈ K → ‖w j t‖ ≤ C₃ * C₄^j := by
  obtain ⟨r, hr, hu⟩ := hK.exists_cthickening_subset_open hU hKU
  let R := min 1 r
  have hR : 0 < R := lt_min one_pos hr
  refine ⟨(4/R)^4 * A, (4/R)^4 * D, by positivity, by positivity, ?_⟩
  intro j t ht
  have ht' : closedBall t R ⊆ U :=
    (closedBall_subset_closedBall (min_le_right 1 r)).trans
      ((closedBall_subset_cthickening ht r).trans hu)
  have he (z : ℂ) (hz : z ∈ U) (hn : z.im ≠ 0) :
      delta z ^ (4 * (j + 1)) * ‖w j z‖ ≤ A * D^j := by
    have hd := delta_pos hn
    calc
      _ ≤ delta z ^ (4 * (j + 1)) * (A * (D / delta z ^ 4)^j) := by
        gcongr; exact hb j z hz hn
      _ = delta z ^ 4 * (A * D^j) := by
        rw [pow_mul, pow_succ, div_pow]; field_simp
      _ ≤ _ := mul_le_of_le_one_left (by positivity) (pow_le_one₀ hd.le (delta_le z))
  refine (remove_loss hR (min_le_left _ _) ht' (by positivity) (by omega) (hw j) he).trans ?_
  rw [pow_mul, pow_succ, mul_pow ((4/R)^4) D]
  exact le_of_eq (by ring)

end PrimePeriod.Converge
