-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Mathlib
@[expose] public section
noncomputable section

open Set Filter Topology Metric
namespace PrimePeriod.Rigidity.AnalyticFlow
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- We evaluate at 1. Keeping it in the interior gives two-sided derivatives. -/
abbrev Time := ↥(Icc (-2 : ℝ) 2)
abbrev Curve (E : Type) [TopologicalSpace E] := C(Time, E)

/-- Evaluate a multilinear coefficient pointwise on a tuple of continuous paths. -/
def liftCoeff {n : ℕ} (p : E [×n]→L[ℝ] E) :
    MultilinearMap (RingHom.id ℝ) (fun _ : Fin n => Curve E) (Curve E) where
  toFun u := ⟨fun s => p (fun i => u i s),
    p.cont.comp (continuous_pi fun i => (u i).continuous)⟩
  map_update_add' := by
    intro inst u i a b
    ext s
    exact (p.compContinuousLinearMap (fun _ => ContinuousMap.evalCLM ℝ s)).map_update_add u i a b
  map_update_smul' := by
    intro inst u i c a
    ext s
    exact (p.compContinuousLinearMap (fun _ => ContinuousMap.evalCLM ℝ s)).map_update_smul u i c a

lemma liftCoeff_bound {n : ℕ} (p : E [×n]→L[ℝ] E) (u : Fin n → Curve E) :
    ‖liftCoeff p u‖ ≤ ‖p‖ * ∏ i, ‖u i‖ := by
  apply (ContinuousMap.norm_le _ (by positivity)).2
  intro s
  apply (p.le_opNorm (fun i => u i s)).trans
  apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
  have h : (∏ i, ‖u i s‖₊) ≤ ∏ i, ‖u i‖₊ :=
    Finset.prod_le_prod fun i _ => (u i).norm_coe_le_norm s
  simpa using (NNReal.coe_le_coe.mpr h)

def liftSeries (p : FormalMultilinearSeries ℝ E E) :
    FormalMultilinearSeries ℝ (Curve E) (Curve E) :=
  fun n => (liftCoeff (p n)).mkContinuous ‖p n‖ (liftCoeff_bound _)

lemma radius_le (p : FormalMultilinearSeries ℝ E E) : p.radius ≤ (liftSeries p).radius :=
  FormalMultilinearSeries.radius_le_of_le fun n =>
    (liftCoeff (p n)).mkContinuous_norm_le (norm_nonneg _) (liftCoeff_bound _)

def applyField (F : C(E, E)) (u : Curve E) : Curve E := F.comp u

variable [CompleteSpace E]

/-- Lift the Taylor series at a point to the constant curve at that point. -/
lemma analytic_applyField (F : C(E, E)) (x : E) (h : AnalyticAt ℝ F x) :
    AnalyticAt ℝ (applyField F) (ContinuousMap.const Time x) := by
  obtain ⟨p, r, hp⟩ := h
  have hr := hp.r_le.trans (radius_le p)
  refine ⟨liftSeries p, r, hr, hp.r_pos, ?_⟩
  intro y hy
  have hsum := ((liftSeries p).summable_norm_apply (eball_subset_eball hr hy)).of_norm
  convert hsum.hasSum using 1
  ext s
  have hs : y s ∈ eball (0 : E) r := by
    simp only [mem_eball, edist_dist, dist_zero_right] at hy ⊢
    exact lt_of_le_of_lt (ENNReal.ofReal_le_ofReal (y.norm_coe_le_norm s)) hy
  exact (hp.hasSum hs).unique ((ContinuousMap.evalCLM ℝ s).hasSum hsum.hasSum)

end PrimePeriod.Rigidity.AnalyticFlow
