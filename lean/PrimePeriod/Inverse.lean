-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Mathlib
@[expose] public section
noncomputable section
open Set Filter Topology Finset
namespace PrimePeriod

theorem stationary_of_square_sum {q : ℕ} {b : ℝ} {f g : ℝ → ℝ}
    (hg : AnalyticAt ℝ g b) (hne : deriv g b ≠ 0)
    (d w : ℕ → ℝ → ℝ) (hd : ∀ i ∈ range q, DifferentiableAt ℝ (d i) b ∧ d i b = 0)
    (hw : ∀ i ∈ range q, DifferentiableAt ℝ (w i) b)
    (heq : ∀ᶠ x in 𝓝 b, f (g x) = -∑ i ∈ range q, (d i x)^2 / 2 * w i x) :
    HasDerivAt f 0 (g b) := by
  have hterm (i : ℕ) (hi : i ∈ range q) :
      HasDerivAt (fun x => (d i x)^2 / 2 * w i x) 0 b := by
    obtain ⟨hdi, hzero⟩ := hd i hi
    have hsq : HasDerivAt (fun x => (d i x)^2) 0 b := by
      have h := hdi.hasDerivAt.mul hdi.hasDerivAt
      simp [hzero] at h
      simp only [pow_two]
      exact h
    have hhalf : HasDerivAt (fun x => (d i x)^2 / 2) 0 b := by
      simpa using hsq.div_const (2 : ℝ)
    have h := hhalf.mul (hw i hi).hasDerivAt
    simp [hzero] at h
    exact h
  have hsum (s : Finset ℕ) (hs : s ⊆ range q) :
      HasDerivAt (fun x => ∑ i ∈ s, (d i x)^2 / 2 * w i x) 0 b := by
    induction s using Finset.induction_on with
    | empty =>
      simpa using (hasDerivAt_const b (0 : ℝ))
    | @insert i s hi ih =>
      have hiq : i ∈ range q := hs (Finset.mem_insert_self i s)
      have hsub : s ⊆ range q := by
        intro j hj
        exact hs (Finset.mem_insert_of_mem hj)
      simp only [Finset.sum_insert hi]
      have h := (hterm i hiq).add (ih hsub)
      rw [zero_add] at h
      exact h
  have hfg : HasDerivAt (fun x => f (g x)) 0 b := by
    have hneg :
        HasDerivAt (fun x => -∑ i ∈ range q, (d i x)^2 / 2 * w i x) 0 b := by
      have h := (hsum (range q) (by exact fun _ h => h)).neg
      rw [neg_zero] at h
      exact h
    exact hneg.congr_of_eventuallyEq heq
  have recover (u : ℝ → ℝ) (v : ℝ) (hu : HasDerivAt u v (g b))
      (hub : u (g b) = b) (hur : ∀ᶠ y in 𝓝 (g b), g (u y) = y) :
      HasDerivAt f 0 (g b) := by
    have houter : HasDerivAt (fun x => f (g x)) 0 (u (g b)) := by
      rw [hub]
      exact hfg
    have hc := houter.comp (g b) hu
    rw [zero_mul] at hc
    apply hc.congr_of_eventuallyEq
    filter_upwards [hur] with y hy
    exact congrArg f hy.symm
  have hinv := hg.hasStrictDerivAt.to_localInverse hne
  have hleft := (hg.hasStrictDerivAt.eventually_left_inverse hne).self_of_nhds
  have hright := hg.hasStrictDerivAt.eventually_right_inverse hne
  exact recover _ _ hinv.hasDerivAt hleft hright

end PrimePeriod
