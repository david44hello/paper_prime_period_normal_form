-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Mathlib
public import PrimePeriod.ConvergeCentered
public import PrimePeriod.ConvergeEvalJet

@[expose] public section
noncomputable section

namespace PrimePeriod.Converge
open Set Metric Filter Topology
open scoped NNReal


open PrimePeriod.Passage (tcoef)

lemma tcoef_eq (f : ℝ → ℝ) (i : ℕ) : tcoef f i = realCoeff f i := by
  rw [tcoef,realCoeff,div_eq_inv_mul]

lemma trunc_analytic (u : Rows) (j : ℕ) (y t : ℝ) : AnalyticAt ℝ (truncReal u j y t) 0 := by
  unfold truncReal
  fun_prop

lemma trunc_coeff (u : Rows) (j : ℕ) (y t : ℝ) (i : ℕ) (hi : i < j) :
    tcoef (truncReal u j y t) i = u i y t := by
  let a (n : ℕ) := if n < j then (u n y t : ℂ) else 0
  let P := fun s : ℂ => ∑ n ∈ Finset.range j, s^n • a n
  have hP : AnalyticAt ℂ P 0 := by unfold P; fun_prop
  have hs (s : ℂ) (_ : s ∈ ball (0:ℂ) 1) : HasSum (fun n => s^n • a n) (P s) := by
    refine hasSum_sum_of_ne_finset_zero ?_
    intro n hn
    simp [a,show ¬n < j from mt Finset.mem_range.mpr hn]
  have he (s : ℝ) : P s = (truncReal u j y t s : ℂ) := by
    unfold P truncReal
    push_cast
    refine Finset.sum_congr rfl fun n hn => ?_
    simp [a,Finset.mem_range.mp hn]
  rw [tcoef_eq]
  apply Complex.ofReal_injective
  rw [← coeff_restrict hP (Eventually.of_forall he), coeff_of_sum zero_lt_one hs i]
  exact ite_eq_left hi

lemma trunc_zero (u : Rows) (j : ℕ) (y t : ℝ) (h0 : u 0 y t = 0) :
    truncReal u j y t 0 = 0 := by
  cases j with
  | zero => simp [truncReal]
  | succ j => simpa [tcoef,h0] using trunc_coeff u (j+1) y t 0 (Nat.succ_pos j)

abbrev Triple := ℝ × ℝ × ℝ
def graph (u p : ℝ → ℝ) (s : ℝ) : Triple := (s,u s,p s)

lemma graph_analytic {u p : ℝ → ℝ} (hu : AnalyticAt ℝ u 0) (hp : AnalyticAt ℝ p 0) :
    AnalyticAt ℝ (graph u p) 0 := analyticAt_id.prod (hu.prod hp)

lemma iterated_real_map {E G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    [NormedAddCommGroup G] [NormedSpace ℝ G] (L : E →L[ℝ] G) {f : ℝ → E}
    (hf : AnalyticAt ℝ f 0) (n : ℕ) :
    L (iteratedDeriv n f 0) = iteratedDeriv n (L ∘ f) 0 := by
  rw [iteratedDeriv_eq_iteratedFDeriv, iteratedDeriv_eq_iteratedFDeriv,
    L.iteratedFDeriv_comp_left (hf.contDiffAt (n := n)) le_rfl]
  rfl

lemma graph_iterate {u p : ℝ → ℝ} (hu : AnalyticAt ℝ u 0) (hp : AnalyticAt ℝ p 0)
    (i : ℕ) :
    iteratedDeriv i (graph u p) 0 =
    (iteratedDeriv i id (0:ℝ),iteratedDeriv i u 0,iteratedDeriv i p 0) := by
  have hh := graph_analytic hu hp
  exact Prod.ext (iterated_real_map (ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)) hh i)
    (Prod.ext (iterated_real_map ((ContinuousLinearMap.fst ℝ ℝ ℝ).comp
      (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))) hh i)
      (iterated_real_map ((ContinuousLinearMap.snd ℝ ℝ ℝ).comp
      (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))) hh i))

lemma first_drop {H : Triple → ℝ} (hh : AnalyticAt ℝ H 0)
    (h₁ : HasDerivAt (fun u => H (0,u,0)) 0 0)
    (h₂ : HasDerivAt (fun p => H (0,0,p)) 0 0)
    {n : ℕ} (hn : n = 1) (x z : Fin n → Triple) (h : ∀ i, (x i).1 = (z i).1) :
    iteratedFDeriv ℝ n H 0 x = iteratedFDeriv ℝ n H 0 z := by
  subst n
  have ha : HasDerivAt (fun u : ℝ => ((0:ℝ),u,(0:ℝ))) (0,1,0) 0 :=
    (hasDerivAt_const _ _).prodMk ((hasDerivAt_id' _).prodMk (hasDerivAt_const _ _))
  have hb : HasDerivAt (fun p : ℝ => ((0:ℝ),(0:ℝ),p)) (0,0,1) 0 :=
    (hasDerivAt_const _ _).prodMk ((hasDerivAt_const _ _).prodMk (hasDerivAt_id' _))
  have hA := (hh.differentiableAt.hasFDerivAt.comp_hasDerivAt_of_eq 0 ha rfl).unique h₁
  have hB := (hh.differentiableAt.hasFDerivAt.comp_hasDerivAt_of_eq 0 hb rfl).unique h₂
  have he : x 0 - z 0 = ((x 0).2.1 - (z 0).2.1) • ((0,1,0) : Triple) +
      ((x 0).2.2 - (z 0).2.2) • ((0,0,1) : Triple) := by
    ext <;> simp [h 0]
  rw [iteratedFDeriv_one_apply, iteratedFDeriv_one_apply, ← sub_eq_zero, ← map_sub,
    he, map_add, map_smul, map_smul, hA, hB]
  simp

/-- Discarding coefficients of u,p of order ≥ j preserves the order j
coefficient of a nonlinearity with no linear state term. -/
theorem truncate_substitution {H : Triple → ℝ} (hh : AnalyticAt ℝ H 0)
    (h₁ : HasDerivAt (fun u => H (0,u,0)) 0 0)
    (h₂ : HasDerivAt (fun p => H (0,0,p)) 0 0)
    {u p : Rows} {j : ℕ} {y t : ℝ} {A B : ℝ → ℝ}
    (ha : AnalyticAt ℝ A 0) (hb : AnalyticAt ℝ B 0)
    (hu : ∀ i ≤ j, tcoef A i = u i y t) (hp : ∀ i ≤ j, tcoef B i = p i y t)
    (hu0 : u 0 y t = 0) (hp0 : p 0 y t = 0) :
    tcoef (H ∘ graph A B) j =
      realCoeff (H ∘ graph (truncReal u j y t) (truncReal p j y t)) j := by
  have hA : A 0 = 0 := by simpa [tcoef,hu0] using hu 0 (Nat.zero_le _)
  have hB : B 0 = 0 := by simpa [tcoef,hp0] using hp 0 (Nat.zero_le _)
  have he : graph A B 0 = 0 := by simp [graph,hA,hB]
  have he' : graph (truncReal u j y t) (truncReal p j y t) 0 = 0 := by
    simp [graph,trunc_zero u j y t hu0,trunc_zero p j y t hp0]
  have hC := graph_analytic ha hb
  have hC' := graph_analytic (trunc_analytic u j y t) (trunc_analytic p j y t)
  have hg : AnalyticAt ℝ H (graph A B 0) := he.symm ▸ hh
  have hg' : AnalyticAt ℝ H (graph (truncReal u j y t) (truncReal p j y t) 0) := he'.symm ▸ hh
  rw [tcoef_eq,realCoeff,realCoeff,iteratedDeriv_vcomp_eq_sum_orderedFinpartition
    (hg.contDiffAt (n := j)) hC.contDiffAt le_rfl,
    iteratedDeriv_vcomp_eq_sum_orderedFinpartition (hg'.contDiffAt (n := j)) hC'.contDiffAt le_rfl,
    he,he']
  congr 1
  apply Finset.sum_congr rfl
  intro c _
  by_cases h : c.length = 1
  · apply first_drop hh h₁ h₂ h
    intro i
    rw [graph_iterate ha hb, graph_iterate (trunc_analytic _ _ _ _) (trunc_analytic _ _ _ _)]
  congr 1
  funext i
  rw [graph_iterate ha hb, graph_iterate (trunc_analytic _ _ _ _) (trunc_analytic _ _ _ _)]
  have hi := part_lt c h i
  have hn : ((c.partSize i).factorial : ℝ) ≠ 0 := by positivity
  exact Prod.ext rfl (Prod.ext
    ((div_left_inj₀ hn).mp ((hu _ hi.le).trans (trunc_coeff _ _ _ _ _ hi).symm))
    ((div_left_inj₀ hn).mp ((hp _ hi.le).trans (trunc_coeff _ _ _ _ _ hi).symm)))

end PrimePeriod.Converge
