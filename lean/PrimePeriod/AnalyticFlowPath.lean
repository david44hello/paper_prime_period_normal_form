-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import PrimePeriod.AnalyticFlowSeries
public import PrimePeriod.Implicit
@[expose] public section
noncomputable section

open Set Filter Topology Metric
namespace PrimePeriod.Rigidity.AnalyticFlow
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Extend paths constantly at both ends for use with real interval integrals. -/
def clamp (s : ℝ) : Time := projIcc (-2) 2 (by norm_num) s

lemma coe_clamp {s : ℝ} (hs : s ∈ Icc (-2 : ℝ) 2) : (clamp s : ℝ) = s := by
  unfold clamp
  rw [projIcc_of_mem _ hs]

def extend (u : Curve E) (s : ℝ) := u (clamp s)

omit [NormedSpace ℝ E] in
lemma continuous_extend (u : Curve E) : Continuous (extend u) :=
  u.continuous.comp (continuous_projIcc (h := (by norm_num : (-2 : ℝ) ≤ 2)))

def constant : E →L[ℝ] Curve E :=
  LinearMap.mkContinuous
    { toFun := ContinuousMap.const Time
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl } 1
    (fun x => by
      rw [one_mul]
      exact (ContinuousMap.norm_le _ (norm_nonneg _)).2 fun _ => le_rfl)

variable [CompleteSpace E]

def primitive (u : Curve E) (s : ℝ) := ∫ t in (0 : ℝ)..s, extend u t

lemma primitive_deriv (u : Curve E) (s : ℝ) :
    HasDerivAt (primitive u) (extend u s) s :=
  intervalIntegral.integral_hasDerivAt_right
    ((continuous_extend u).intervalIntegrable _ _)
    ((continuous_extend u).stronglyMeasurableAtFilter _ _) (continuous_extend u).continuousAt

def integrate : Curve E →L[ℝ] Curve E :=
  LinearMap.mkContinuous
    { toFun := fun u => ⟨fun s => primitive u s,
        (continuous_iff_continuousAt.mpr
          (fun s => (primitive_deriv u s).continuousAt)).comp continuous_subtypeVal⟩
      map_add' := by
        intro u v
        ext s
        exact intervalIntegral.integral_add ((continuous_extend u).intervalIntegrable 0 (s : ℝ))
          ((continuous_extend v).intervalIntegrable 0 (s : ℝ))
      map_smul' := by
        intro c u
        ext s
        exact intervalIntegral.integral_smul c (extend u) }
    2 (by
      intro u
      apply (ContinuousMap.norm_le _ (by positivity)).2
      intro s
      apply (intervalIntegral.norm_integral_le_of_norm_le_const
        (a := 0) (b := (s : ℝ)) (C := ‖u‖) (f := extend u)
        (fun t _ => u.norm_coe_le_norm (clamp t))).trans
      rw [sub_zero, mul_comm]
      exact mul_le_mul_of_nonneg_right (abs_le.mpr s.property) (norm_nonneg _))

/-- The equation for paths in normalized time, with initial data and duration as parameters. -/
def residual (F : C(E, E)) (z : (E × ℝ) × Curve E) : Curve E :=
  z.2 - (constant z.1.1 + z.1.2 • integrate (applyField F z.2))

lemma residual_analytic (F : C(E, E)) (x : E) (hF : AnalyticAt ℝ F x) :
    AnalyticAt ℝ (residual F) ((x, 0), constant x) := by
  have ha : AnalyticAt ℝ (fun z : (E × ℝ) × Curve E => z.1.1) ((x, 0), constant x) :=
    analyticAt_fst.comp analyticAt_fst
  have hb : AnalyticAt ℝ (fun z : (E × ℝ) × Curve E => z.1.2) ((x, 0), constant x) :=
    analyticAt_snd.comp analyticAt_fst
  have hc : AnalyticAt ℝ (fun z : (E × ℝ) × Curve E => applyField F z.2) ((x, 0), constant x) :=
    (analytic_applyField F x hF).comp_of_eq analyticAt_snd rfl
  exact analyticAt_snd.sub (((constant (E := E)).analyticAt _).comp ha |>.add
    (hb.fun_smul (((integrate (E := E)).analyticAt _).comp hc)))

/-- At duration zero, the residual is a translation in the curve variable.
Its derivative in that variable is therefore the identity on the path space. -/
lemma implicit_paths (F : C(E, E)) (x : E) (hF : AnalyticAt ℝ F x) :
    ∃ (V : Set E) (r : ℝ) (g : E × ℝ → Curve E), IsOpen V ∧ x ∈ V ∧ 0 < r ∧
      ∀ v ∈ V, ∀ t ∈ Ioo (-r) r, AnalyticAt ℝ g (v, t) ∧
        g (v, t) = constant v + t • integrate (applyField F (g (v, t))) := by
  have h0 : residual F ((x, 0), constant x) = 0 := by simp [residual]
  have hd : HasFDerivAt (fun u => residual F ((x, 0), u))
      (ContinuousLinearEquiv.refl ℝ (Curve E) : Curve E →L[ℝ] Curve E) (constant x) := by
    simp only [residual, zero_smul, add_zero]
    exact (hasFDerivAt_id _).sub_const _
  obtain ⟨U, W, g, hU, hx, _, _, _, hga, hgw, hiff⟩ :=
    (residual_analytic F x hF).exists_analyticOnNhd_implicit h0
      (ContinuousLinearEquiv.refl ℝ (Curve E)) hd
  obtain ⟨r, hr, hsub⟩ := Metric.mem_nhds_iff.mp (hU.mem_nhds hx)
  refine ⟨ball x r, r, g, isOpen_ball, mem_ball_self hr, hr, ?_⟩
  intro v hv t ht
  have hu : (v, t) ∈ U := by
    apply hsub
    rw [mem_ball, Prod.dist_eq, max_lt_iff, Real.dist_eq, sub_zero, abs_lt]
    exact ⟨hv, ht⟩
  exact ⟨hga _ hu, sub_eq_zero.mp ((hiff _ hu _ (hgw _ hu)).mpr rfl)⟩

lemma path_eq {F : C(E, E)} {v : E} {t : ℝ} {w : Curve E}
    (hw : w = constant v + t • integrate (applyField F w))
    {s : ℝ} (hs : s ∈ Icc (-2 : ℝ) 2) :
    extend w s = v + t • primitive (applyField F w) s := by
  have he := congrArg (fun z : Curve E => z (clamp s)) hw
  change extend w s = v + t • primitive (applyField F w) (clamp s) at he
  rwa [coe_clamp hs] at he

lemma path_start {F : C(E, E)} {v : E} {t : ℝ} {w : Curve E}
    (hw : w = constant v + t • integrate (applyField F w)) :
    extend w 0 = v := by
  rw [path_eq hw (by norm_num : (0 : ℝ) ∈ Icc (-2 : ℝ) 2)]
  simp [primitive]

lemma path_deriv {F : C(E, E)} {v : E} {t : ℝ} {w : Curve E}
    (hw : w = constant v + t • integrate (applyField F w))
    {s : ℝ} (hs : s ∈ Ioo (-2 : ℝ) 2) :
    HasDerivAt (extend w) (t • F (extend w s)) s := by
  apply ((primitive_deriv (applyField F w) s).const_smul t |>.const_add v).congr_of_eventuallyEq
  filter_upwards [isOpen_Ioo.mem_nhds hs] with z hz
  exact path_eq hw (Ioo_subset_Icc_self hz)

end PrimePeriod.Rigidity.AnalyticFlow
