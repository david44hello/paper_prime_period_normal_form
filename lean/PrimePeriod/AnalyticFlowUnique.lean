-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Mathlib
@[expose] public section
noncomputable section

open Set Filter Topology Metric
namespace PrimePeriod.Rigidity.AnalyticFlow
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

/-- Local Lipschitz bounds suffice, by compactness of the two trajectories. -/
lemma uniqueOn {F : E → E} (hF : ∀ x, AnalyticAt ℝ F x) {f g : ℝ → E}
    {a b : ℝ}
    (hf : ∀ t ∈ Icc a b, HasDerivAt f (F (f t)) t)
    (hg : ∀ t ∈ Icc a b, HasDerivAt g (F (g t)) t)
    (ha : f a = g a) : EqOn f g (Icc a b) := by
  have cf : ContinuousOn f (Icc a b) := fun t ht => (hf t ht).continuousAt.continuousWithinAt
  have cg : ContinuousOn g (Icc a b) := fun t ht => (hg t ht).continuousAt.continuousWithinAt
  let S := f '' Icc a b ∪ g '' Icc a b
  have hS : IsCompact S := (isCompact_Icc.image_of_continuousOn cf).union
    (isCompact_Icc.image_of_continuousOn cg)
  have hD : ContDiff ℝ 1 F := contDiff_iff_contDiffAt.mpr fun x => (hF x).contDiffAt
  obtain ⟨K, hK⟩ := LocallyLipschitzOn.exists_lipschitzOnWith_of_compact hS
    hD.locallyLipschitz.locallyLipschitzOn
  have mf : MapsTo f (Icc a b) S := fun _ ht => Or.inl (mem_image_of_mem f ht)
  have mg : MapsTo g (Icc a b) S := fun _ ht => Or.inr (mem_image_of_mem g ht)
  exact ODE_solution_unique_of_mem_Icc_right (v := fun _ => F) (s := fun _ => S)
    (fun _ _ => hK) cf (fun t ht => (hf t (Ico_subset_Icc_self ht)).hasDerivWithinAt)
    (fun _ ht => mf (Ico_subset_Icc_self ht)) cg
    (fun t ht => (hg t (Ico_subset_Icc_self ht)).hasDerivWithinAt)
    (fun _ ht => mg (Ico_subset_Icc_self ht)) ha

end PrimePeriod.Rigidity.AnalyticFlow
