-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Mathlib
public import PrimePeriod.Passage
@[expose] public section
noncomputable section
open Set Filter Topology Finset
namespace PrimePeriod

private theorem tcoef_pow_at_zero (n i : ℕ) :
    Passage.tcoef (fun z => z ^ n) i = if i = n then 1 else 0 := by
  unfold Passage.tcoef
  rw [iteratedDeriv_pow]
  rcases lt_trichotomy i n with h | h | h
  · simp [h.ne, zero_pow (Nat.sub_pos_of_lt h).ne']
  · subst i
    have hn : (n.factorial : ℝ) ≠ 0 := by positivity
    simp [Nat.descFactorial_self, nsmul_eq_mul, hn]
  · simp [h.ne', Nat.descFactorial_eq_zero_iff_lt.mpr h]

private theorem tcoef_pow_mul {g : ℝ → ℝ} (hg : AnalyticAt ℝ g 0)
    (n i : ℕ) :
    Passage.tcoef (fun z => z ^ n * g z) i =
      if n ≤ i then Passage.tcoef g (i - n) else 0 := by
  have hp : AnalyticAt ℝ (fun z : ℝ => z ^ n) 0 := by fun_prop
  rw [Passage.Taylor.tcoef_mul hp hg]
  simp [tcoef_pow_at_zero, ite_mul, Nat.lt_succ_iff]

private theorem tcoef_const_at_zero (v : ℝ) (i : ℕ) :
    Passage.tcoef (fun _ => v) i = if i = 0 then v else 0 := by
  have hc : iteratedDeriv i (fun _ : ℝ => v) =
      fun _ => if i = 0 then v else 0 := by
    induction i with
    | zero =>
      funext x
      simp
    | succ j ih =>
      rw [iteratedDeriv_succ, ih]
      funext x
      simp
  unfold Passage.tcoef
  rw [hc]
  by_cases hi : i = 0 <;> simp [hi]

private theorem tcoef_monomial (n : ℕ) (v : ℝ) (i : ℕ) :
    Passage.tcoef (fun z => z ^ n * v) i =
      if i = n then v else 0 := by
  have hv : AnalyticAt ℝ (fun _ : ℝ => v) 0 := analyticAt_const
  rw [tcoef_pow_mul hv, tcoef_const_at_zero]
  split_ifs <;> first | rfl | omega

theorem leading_order {f g : ℝ → ℝ} {n : ℕ} (hg : AnalyticAt ℝ g 0)
    (h : ∀ᶠ z in 𝓝 0, f z = z^n * g z) :
    (∀ i < n, Passage.tcoef f i = 0) ∧ Passage.tcoef f n = g 0 := by
  have he : f =ᶠ[𝓝 0] (fun z => z ^ n * g z) := h
  constructor
  · intro i hi
    rw [Passage.Taylor.tcoef_congr he, tcoef_pow_mul hg, if_neg (not_le.mpr hi)]
  · rw [Passage.Taylor.tcoef_congr he, tcoef_pow_mul hg]
    simp [Passage.tcoef]

theorem subtract_monomial {f : ℝ → ℝ} (hf : AnalyticAt ℝ f 0)
    (n : ℕ) (v : ℝ) (i : ℕ) :
    Passage.tcoef (fun z ↦ f z - z^n * v) i =
      Passage.tcoef f i - (if i = n then v else 0) := by
  have hm : AnalyticAt ℝ (fun z : ℝ => z ^ n * v) 0 := by fun_prop
  have hd : Passage.tcoef (fun z => f z - z ^ n * v) i =
      Passage.tcoef f i - Passage.tcoef (fun z => z ^ n * v) i := by
    unfold Passage.tcoef
    rw [iteratedDeriv_fun_sub, sub_div]
    · apply hf.contDiffAt
    · apply hm.contDiffAt
  rw [hd, tcoef_monomial]

end PrimePeriod
