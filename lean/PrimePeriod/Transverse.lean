-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Mathlib
@[expose] public section
noncomputable section
open Set Filter Topology Finset
namespace PrimePeriod

private theorem chain_nonpos {q : ℕ} {k v : ℕ → ℝ}
    (hk : ∀ i < q, 0 < k i) :
    ∀ i ∈ range q, -k i * (v (i+1) - v i)^2 ≤ 0 := by
  intro i hi
  exact mul_nonpos_of_nonpos_of_nonneg
    (neg_nonpos.mpr (hk i (mem_range.mp hi)).le) (sq_nonneg _)

private theorem chain_constant {q : ℕ} {k v : ℕ → ℝ}
    (hk : ∀ i < q, 0 < k i)
    (hsum : (∑ i ∈ range q, -k i * (v (i+1) - v i)^2) = 0) :
    ∀ i ≤ q, v i = v 0 := by
  have hzero :=
    (Finset.sum_eq_zero_iff_of_nonpos (chain_nonpos (v := v) hk)).mp hsum
  intro i hi
  induction i with
  | zero => rfl
  | succ i ih =>
    have hlt : i < q := hi
    have hsq : (v (i+1) - v i)^2 = 0 :=
      (mul_eq_zero.mp (hzero i (mem_range.mpr hlt))).resolve_left
        (neg_ne_zero.mpr (hk i hlt).ne')
    have hdiff : v (i+1) - v i = 0 := by
      by_contra h
      exact (pow_ne_zero 2 h) hsq
    exact (sub_eq_zero.mp hdiff).trans (ih (Nat.le_of_lt hlt))

theorem strict_anchored_form {q : ℕ} {k v : ℕ → ℝ}
    (hk : ∀ i < q, 0 < k i) (ha : v 0 = 0) (hn : ∃ i ≤ q, v i ≠ 0) :
    (∑ i ∈ range q, -k i * (v (i+1) - v i)^2) < 0 := by
  refine lt_of_le_of_ne (Finset.sum_nonpos (chain_nonpos (v := v) hk)) ?_
  intro hsum
  obtain ⟨i, hi, hne⟩ := hn
  exact hne ((chain_constant hk hsum i hi).trans ha)

/-- A cyclic chain with a common vertex displacement at both ends. -/
theorem quadratic_max {q : ℕ} {k v : ℕ → ℝ} (hk : ∀ i < q, 0 < k i) :
    (∑ i ∈ range q, -k i * (v (i+1) - v i)^2) = 0 ↔
      ∀ i ≤ q, v i = v 0 := by
  constructor
  · exact chain_constant hk
  · intro hv
    apply Finset.sum_eq_zero
    intro i hi
    have hlt : i < q := mem_range.mp hi
    simp [hv (i+1) (Nat.succ_le_of_lt hlt), hv i (Nat.le_of_lt hlt)]

end PrimePeriod
