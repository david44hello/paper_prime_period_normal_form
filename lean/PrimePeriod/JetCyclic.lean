-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import PrimePeriod.JetInverse
public import PrimePeriod.AnchorJets
public import PrimePeriod.Cylinder
public import PrimePeriod.Telescope

@[expose] public section

/-!
# Residual action and its cyclic variations

The adjacent endpoints are evaluated at phases differing by the step
plus the displacement increment. Consequently the residual action equals
the old action under the pointwise change on every closed row, including
every cyclic coordinate variation.
-/

noncomputable section
namespace PrimePeriod.JetChanges
open Set Filter Topology Finset AnchorJets

variable {a W : Vertex} {L : Edge} {μ y t s : ℝ} {p q i : ℕ} {u v : ℕ → ℝ}

theorem close_step (p : ℕ) (hq : 0 < q) :
    (q : ℝ) * step p q = p * (2 * Real.pi) := by
  have hn : (q : ℝ) ≠ 0 := by positivity
  rw [step, Nat.cast_ofNat]
  field_simp

theorem phase_close (hc : (q : ℝ) * t = p * (2 * Real.pi)) (y : ℝ) :
    phase y t q = phase y t 0 + p * (2 * Real.pi) := by
  simp [phase, hc]

theorem phase_next (y t : ℝ) (v : ℕ → ℝ) (i : ℕ) :
    phase y t i + v i + t + (v (i+1) - v i) = phase y t (i+1) + v (i+1) := by
  unfold phase
  push_cast
  ring

theorem amp_add (μ s u v : ℝ) : amp μ (amp μ s u) v = amp μ s (u+v) := by
  unfold amp
  rw [mul_add, Real.exp_add, mul_assoc]

theorem amp_next (μ s : ℝ) (v : ℕ → ℝ) (i : ℕ) :
    amp μ (amp μ s (v i)) (v (i+1) - v i) = amp μ s (v (i+1)) := by
  rw [amp_add, show v i + (v (i+1) - v i) = v (i+1) by ring]

theorem action_transformed (L : Edge) (a : Vertex) (μ : ℝ) (q : ℕ)
    (y t s : ℝ) (v : ℕ → ℝ) :
    action (transformed L a μ) μ q y t s v = action L μ q y t s (chain a μ y t s v) := by
  apply sum_congr rfl
  intro i _
  unfold transformed
  rw [phase_next, amp_next, amp_add]
  dsimp only [chain, change]
  congr 1 <;> ring

/-- Telescoping needs only periodicity of the potential. -/
theorem action_delta (hc : (q : ℝ) * t = p * (2 * Real.pi))
    (hp : ∀ z, Function.Periodic (fun x => W x z t) (2 * Real.pi))
    (μ y s : ℝ) (hv : v q = v 0) :
    action (delta W μ) μ q y t s v = 0 := by
  let f := fun i => W (phase y t i + v i) (amp μ s (v i)) t
  have he : f q = f 0 := by
    dsimp only [f]
    rw [phase_close hc, hv, add_right_comm _ ((p : ℝ) * (2 * Real.pi)) (v 0)]
    exact (hp _).nat_mul p _
  calc
    _ = ∑ i ∈ range q, (f (i+1) - f i) := by
      apply sum_congr rfl
      intro i _
      unfold delta
      rw [phase_next, amp_next]
    _ = 0 := by rw [sum_range_sub, he, sub_self]

theorem action_residual (hc : (q : ℝ) * t = p * (2 * Real.pi))
    (hp : ∀ z, Function.Periodic (fun x => W x z t) (2 * Real.pi))
    (L : Edge) (a : Vertex) (μ y s : ℝ) (hv : v q = v 0) :
    action (residual L a W μ) μ q y t s v = action L μ q y t s (chain a μ y t s v) := by
  rw [← action_transformed, ← sub_zero (action (transformed L a μ) μ q y t s v),
    ← action_delta hc hp μ y s hv]
  unfold action residual
  rw [sum_sub_distrib]

theorem vary_closed (hv : v q = v 0) (hi : i < q) (w : ℝ) :
    vary q v i w q = vary q v i w 0 := by
  by_cases h : i = 0
  · simp [vary, h, moveAnchor]
  · simp only [vary, ite_eq_right h, Function.update_of_ne hi.ne',
      Function.update_of_ne (Ne.symm h), hv]

/-- The two copies of the anchor undergo the same change by periodicity. -/
theorem chain_vary (hc : (q : ℝ) * t = p * (2 * Real.pi)) (ha : RegularAt a t)
    (hl : ∀ j ≤ q, chain a μ y t s v j = u j) (i : ℕ) (w : ℝ) :
    ∀ j ≤ q, chain a μ y t s (vary q v i w) j =
      vary q u i (change a μ (phase y t i) t s w) j := by
  intro j hj
  by_cases hi : i = 0
  · subst i
    by_cases h : j = 0 ∨ j = q
    · simp only [chain, vary, ite_true, moveAnchor, ite_eq_left h]
      rcases h with rfl | rfl
      · rfl
      · rw [phase_close hc]
        exact congrFun ((ha.change_periodic μ s).nat_mul p _) w
    · simp only [chain, vary, ite_true, moveAnchor, ite_eq_right h]
      exact hl j hj
  · by_cases h : j = i
    · subst j
      simp [chain, vary, hi]
    · simp only [chain, vary, ite_eq_right hi, Function.update_of_ne h]
      exact hl j hj

theorem residual_variation (hc : (q : ℝ) * t = p * (2 * Real.pi))
    (ha : RegularAt a t) (hW : RegularAt W t) (hv : v q = v 0)
    (hl : ∀ j ≤ q, chain a μ y t s v j = u j) (hi : i < q) (L : Edge) :
    (fun w => action (residual L a W μ) μ q y t s (vary q v i w)) =
      (fun w => action L μ q y t s (vary q u i w)) ∘ change a μ (phase y t i) t s := by
  funext w
  rw [action_residual hc hW.periodic L a μ y s (vary_closed hv hi w)]
  exact action_congr (chain_vary hc ha hl i w)

theorem residual_hasDerivAt (hc : (q : ℝ) * t = p * (2 * Real.pi))
    (ha : RegularAt a t) (hW : RegularAt W t) (hv : v q = v 0)
    (hl : ∀ j ≤ q, chain a μ y t s v j = u j) (hi : i < q)
    (hd : DifferentiableAt ℝ (change a μ (phase y t i) t s) (v i))
    {d : ℝ} (hu : HasDerivAt (fun w => action L μ q y t s (vary q u i w)) d (u i)) :
    HasDerivAt (fun w => action (residual L a W μ) μ q y t s (vary q v i w))
      (d * deriv (change a μ (phase y t i) t s) (v i)) (v i) := by
  rw [residual_variation hc ha hW hv hl hi L]
  have he : change a μ (phase y t i) t s (v i) = u i := hl i hi.le
  rw [← he] at hu
  exact hu.comp _ hd.hasDerivAt

end PrimePeriod.JetChanges
