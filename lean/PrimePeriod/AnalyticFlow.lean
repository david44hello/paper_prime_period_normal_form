-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import PrimePeriod.Flow
public import PrimePeriod.AnalyticFlowGlue
@[expose] public section
noncomputable section

/-!
# Analytic dependence for autonomous ODEs

The local construction solves the integral equation on continuous paths
by the analytic implicit function theorem. Uniqueness identifies the time
rescalings and makes overlapping charts agree for nearby initial data.
Here we continue along a prescribed solution and obtain one open set of
initial data and one time interval containing the entire compact arc.
-/

open Set Filter Topology
namespace PrimePeriod.Rigidity
namespace AnalyticFlow
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

variable [CompleteSpace E] {F : E → E} {u : ℝ → E} {T : ℝ}

/-- A chart through time c agrees there with any prescribed trajectory. -/
lemma Chart.agree (A : Chart F (u 0)) (hF : ∀ z, AnalyticAt ℝ F z)
    (hu : ∀ t ∈ Icc 0 T, HasDerivAt u (F (u t)) t)
    {c : ℝ} (hc : c ∈ Icc 0 T) (hA : c < A.hi) :
    A.flow (u 0) c = u c :=
  uniqueOn hF (f := A.flow (u 0)) (g := u) (a := 0) (b := c)
    (fun t ht => A.deriv _ A.mem t (Icc_subset_Ioo A.neg hA ht))
    (fun t ht => hu t ⟨ht.1, ht.2.trans hc.2⟩)
    (A.start _ A.mem) ⟨hc.1, le_rfl⟩

/-- Reachability is open. At a limit time t, restart slightly before t using
the local chart around u(t). Its existence time is fixed before choosing
the restart time, so the new family continues strictly past t. -/
lemma continuation (hT : 0 < T) (hF : ∀ z, AnalyticAt ℝ F z)
    (hu : ∀ t ∈ Icc 0 T, HasDerivAt u (F (u t)) t) :
    ∃ A : Chart F (u 0), T < A.hi := by
  let R : Set ℝ := {t | ∃ A : Chart F (u 0), t < A.hi}
  have hR : IsOpen R := by
    apply isOpen_iff_mem_nhds.mpr
    rintro t ⟨A, hA⟩
    exact mem_of_superset (Iio_mem_nhds hA) fun _ hs => ⟨A, hs⟩
  obtain ⟨A₀⟩ := local_chart F hF (u 0)
  have h0 : (Icc 0 T ∩ R).Nonempty := ⟨0, ⟨le_rfl, hT.le⟩, A₀, A₀.pos⟩
  suffices hr : closure R ∩ Icc 0 T ⊆ R from
    (isPreconnected_Icc.subset_of_closure_inter_subset hR h0 hr)
      (show T ∈ Icc 0 T from ⟨hT.le, le_rfl⟩)
  rintro t ⟨htR, ht⟩
  by_contra hnot
  have ht₀ : 0 < t := by
    exact lt_of_le_of_ne ht.1 (fun he => hnot ⟨A₀, he ▸ A₀.pos⟩)
  obtain ⟨B⟩ := local_chart F hF (u t)
  have hn : (Ioi 0 ∩ Ioi (t - B.hi)) ∩ u ⁻¹' B.V ∈ 𝓝 t :=
    inter_mem (inter_mem (Ioi_mem_nhds ht₀) (Ioi_mem_nhds (sub_lt_self _ B.pos)))
      ((hu t ht).continuousAt.preimage_mem_nhds (B.isOpen.mem_nhds B.mem))
  obtain ⟨c, ⟨⟨hc₀, hct⟩, hcB⟩, A, hcA⟩ := mem_closure_iff_nhds.mp htR _ hn
  have hle : c ≤ t := le_of_not_gt fun h => hnot ⟨A, h.trans hcA⟩
  have hc : c ∈ Icc 0 T := ⟨hc₀.le, hle.trans ht.2⟩
  have hmem : A.flow (u 0) c ∈ B.V := by
    rw [A.agree hF hu hc hcA]
    exact hcB
  obtain ⟨D, hD⟩ := A.append B c hF hc.1 ⟨A.neg.trans_le hc.1, hcA⟩ hmem
  apply hnot
  exact ⟨D, hD.symm ▸ (sub_lt_iff_lt_add.mp hct)⟩

end AnalyticFlow

open AnalyticFlow in
/-- Analytic dependence on initial data and time along a compact solution arc. -/
theorem analytic_flow : FlowPrinciple := by
  intro E _ _ _ F u T hT hF hu
  obtain ⟨A, hA⟩ := continuation hT hF hu
  let r := min (-A.lo) (A.hi - T)
  have hr : 0 < r := lt_min (neg_pos.mpr A.neg) (sub_pos.mpr hA)
  have hsub : Ioo (-r) (T + r) ⊆ Ioo A.lo A.hi := by
    apply Ioo_subset_Ioo
    · exact le_neg.mpr (min_le_left _ _)
    · linarith [show r ≤ A.hi - T from min_le_right _ _]
  refine ⟨A.V, r, A.flow, A.isOpen, A.mem, hr, A.start, ?_, ?_⟩
  · intro v hv t ht
    exact ⟨A.analytic v hv t (hsub ht), A.deriv v hv t (hsub ht)⟩
  · intro v hv w hw hd t ht
    exact uniqueOn hF (f := A.flow v) (g := w)
      (fun s hs => A.deriv v hv s (Icc_subset_Ioo A.neg hA hs)) hd
      ((A.start v hv).trans hw.symm) ht

end PrimePeriod.Rigidity
