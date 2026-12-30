-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import PrimePeriod.Action
@[expose] public section
noncomputable section
open Set Filter Topology Finset
namespace PrimePeriod

theorem weight_regular {L : Edge} {μ R : ℝ} {U : Set ℝ} (C : Chart L μ U R)
    {t : ℝ} (ht : t ∈ U) (y : ℝ) {s b : ℝ} (hr : |amp μ s b| < R)
    (j i : ℕ) :
    let v := fun x : ℝ ↦ Function.update (fun _ : ℕ ↦ b) j x
    DifferentiableAt ℝ (fun x ↦ C.K (phase y t i + v x i)
      (v x (i+1) - v x i) (amp μ s (v x i)) t) b := by
  intro v
  have hv (k : ℕ) : DifferentiableAt ℝ (fun x : ℝ ↦ v x k) b := by
    by_cases hk : k = j
    · subst k
      simp only [v, Function.update_self]
      exact differentiableAt_id
    · simp only [v, Function.update_of_ne hk]
      fun_prop
  have hvb (k : ℕ) : v b k = b := by
    by_cases hk : k = j
    · subst k
      simp [v]
    · simp [v, Function.update_of_ne hk]
  have hc (c : ℝ) : DifferentiableAt ℝ (fun _ : ℝ ↦ c) b := by
    fun_prop
  let g : ℝ → ℝ × ℝ × ℝ × ℝ := fun x ↦
    (phase y t i + v x i, v x (i+1) - v x i, amp μ s (v x i), t)
  have hg : DifferentiableAt ℝ g b := by
    have h₁ := (hc (phase y t i)).add (hv i)
    have h₂ := (hv (i+1)).sub (hv i)
    have h₃ : DifferentiableAt ℝ (fun x ↦ amp μ s (v x i)) b := by
      unfold amp
      exact (hc s).mul ((hc μ).mul (hv i)).exp
    exact h₁.prodMk (h₂.prodMk (h₃.prodMk (hc t)))
  have hK : DifferentiableAt ℝ (edgeMap C.K) (g b) := by
    dsimp only [g]
    rw [hvb (i+1), hvb i, sub_self]
    exact (C.weight t ht (phase y t i + b) 0 (amp μ s b)
      (by simpa only [abs_zero] using C.pos) hr).1.differentiableAt
  exact hK.comp b hg

end PrimePeriod
