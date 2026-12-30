-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import PrimePeriod.Correction
public import PrimePeriod.Main
@[expose] public section
noncomputable section
open Filter Topology Set
namespace PrimePeriod

/-- A periodic change of vertex and an analytic diagonal primitive. The
linear derivative has not yet been removed. -/
structure PrimitiveChart (L : Edge) (μ : ℝ) (U : Set ℝ) (R : ℝ) where
  a : Vertex
  W : Vertex
  regular : ∀ t ∈ U, ∀ y z : ℝ, |z| < R →
    AnalyticAt ℝ (vertexMap a) (y,z,t) ∧ AnalyticAt ℝ (vertexMap W) (y,z,t)
  zero : ∀ t ∈ U, ∀ y, a y 0 t = 0 ∧ W y 0 t = 0
  periodic : ∀ t ∈ U, ∀ z, Function.Periodic (fun y ↦ a y z t) (2*Real.pi) ∧
    Function.Periodic (fun y ↦ W y z t) (2*Real.pi)
  normalized : Diagonal (residual L a W μ) U R

variable {L : Edge} {μ t R : ℝ} {U I : Set ℝ}

theorem PrimitiveChart.to_chart (C : PrimitiveChart L μ U R) (ht : t ∈ U) (hμ : μ ≠ 0) :
    ∃ V ∈ 𝓝 t, ∃ r, Nonempty (Chart L μ V r) := by
  obtain ⟨r,hr,hrR,hU,hf,hc⟩ := C.normalized.flatten ht hμ
  rw [← residual_add] at hf
  apply chart_of_flat hf (Metric.mem_ball_self hr)
  · intro u hu y z hz
    obtain ⟨ha,hW⟩ := C.regular u (hU hu) y z (hz.trans_le hrR)
    exact ⟨ha,hW.add (hc u hu y z hz)⟩
  · intro u hu y
    obtain ⟨ha,hW⟩ := C.zero u (hU hu) y
    exact ⟨ha,by simp [addCorrection,hW,correction,correct]⟩
  · intro u hu z
    obtain ⟨ha,hW⟩ := C.periodic u (hU hu) z
    exact ⟨ha,fun y ↦ congrArg (· + correction (residual L C.a C.W μ) μ y z u) (hW y)⟩

/-- The two-edge Euler equation in the coordinates with constant stationary list. -/
def StationaryDiagonal (F : Edge) (μ : ℝ) (U : Set ℝ) (R : ℝ) : Prop :=
  ∀ t ∈ U, ∀ y z : ℝ, |z| < R →
    slope F (y+t) z t = slope F y z t +
      deriv (fun b ↦ F (y+t+b) 0 (amp μ z b) t) 0

theorem amp_small (hR : 0 < R) (μ : ℝ) :
    ∃ r > 0, r ≤ R ∧ ∀ d z, |d| < r → |z| < r → |amp μ z d| < R := by
  have hc : Continuous (fun p : ℝ × ℝ ↦ |amp μ p.2 p.1|) := by unfold amp; fun_prop
  have hz : |amp μ 0 0| < R := by simpa [amp] using hR
  obtain ⟨ε,hε,he⟩ := Metric.eventually_nhds_iff_ball.mp
    ((hc.tendsto (0,0)).eventually (gt_mem_nhds hz))
  refine ⟨min ε R,lt_min hε hR,min_le_right _ _,fun d z hd hz' ↦ he (d,z) ?_⟩
  simpa [Metric.mem_ball, Prod.dist_eq,Real.dist_eq] using
    And.intro (lt_min_iff.mp hd).1 (lt_min_iff.mp hz').1

theorem endpoint_analytic {W : Vertex} {y d z : ℝ}
    (ha : AnalyticAt ℝ (vertexMap W) (y+t+d,amp μ z d,t)) :
    AnalyticAt ℝ (vertexMap W) (y,z,t) →
    AnalyticAt ℝ (edgeMap (delta W μ)) (y,d,z,t) := by
  intro h0
  have hy : AnalyticAt ℝ (fun p : ℝ × ℝ × ℝ × ℝ ↦ p.1) (y,d,z,t) := analyticAt_fst
  have h2 : AnalyticAt ℝ (fun p : ℝ × ℝ × ℝ × ℝ ↦ p.2) (y,d,z,t) := analyticAt_snd
  have h3 := analyticAt_snd.comp h2
  have ht := analyticAt_snd.comp h3
  have hz := analyticAt_fst.comp h3
  have hd := analyticAt_fst.comp h2
  have hm := hz.mul (((analyticAt_const (v := μ)).mul hd).rexp)
  exact (ha.comp_of_eq (((hy.add ht).add hd).prod (hm.prod ht)) rfl).sub
    (h0.comp_of_eq (hy.prod h3) rfl)

theorem endpoint_slope {W : Vertex} {y z : ℝ}
    (ha : AnalyticAt ℝ (vertexMap W) (y+t,z,t)) :
    HasDerivAt (fun d ↦ W (y+t+d) (amp μ z d) t) (slope (delta W μ) y z t) 0 := by
  have hm : AnalyticAt ℝ (fun d ↦ amp μ z d) 0 :=
    analyticAt_const.mul (((analyticAt_const (v := μ)).mul analyticAt_id).rexp)
  have hp : AnalyticAt ℝ (fun d ↦ (y+t+d,amp μ z d,t)) 0 :=
    (analyticAt_const.add analyticAt_id).prod (hm.prod analyticAt_const)
  have hd : DifferentiableAt ℝ (fun d ↦ W (y+t+d) (amp μ z d) t) 0 :=
    (ha.comp_of_eq hp (by simp [amp])).differentiableAt
  have hs := (hd.hasDerivAt.sub_const (W y z t)).deriv
  change deriv (fun d ↦ W (y+t+d) (amp μ z d) t - W y z t) 0 =
      deriv (fun d ↦ W (y+t+d) (amp μ z d) t) 0 at hs
  unfold slope delta
  rw [hs]
  exact hd.hasDerivAt

theorem consecutive_slope {F : Edge} {W : Vertex} (hs : StationaryDiagonal F μ U R)
    (ht : t ∈ U) {z : ℝ} (hz : |z| < R)
    (hW : ∀ y, AnalyticAt ℝ (vertexMap W) (y,z,t))
    (hprim : ∀ y w, |w| < R → W (y+t) w t - W y w t = F y 0 w t)
    (hF : ∀ y, DifferentiableAt ℝ (fun d ↦ F y d z t) 0) (y : ℝ) :
    let B : Edge := fun x d w u ↦ F x d w u - delta W μ x d w u
    slope B (y+t) z t = slope B y z t := by
  intro B
  have hres (x : ℝ) : slope B x z t = slope F x z t - slope (delta W μ) x z t := by
    have hh := (hF x).hasDerivAt.sub
      ((endpoint_slope (y := x) (μ := μ) (hW (x+t))).sub_const (W x z t))
    exact hh.deriv
  have hsmall : ∀ᶠ b in 𝓝 (0:ℝ), |amp μ z b| < R := by
    have hc : Continuous (fun b ↦ |amp μ z b|) := by unfold amp; fun_prop
    exact (hc.tendsto 0).eventually (gt_mem_nhds (by simpa [amp] using hz))
  have hh := (endpoint_slope (y := y+t) (μ := μ) (hW (y+t+t))).sub
    (endpoint_slope (y := y) (μ := μ) (hW (y+t)))
  have he : HasDerivAt (fun b ↦ F (y+t+b) 0 (amp μ z b) t)
      (slope (delta W μ) (y+t) z t - slope (delta W μ) y z t) 0 := by
    apply hh.congr_of_eventuallyEq
    filter_upwards [hsmall] with b hb
    simp only [Pi.sub_apply, ← hprim (y+t+b) _ hb, add_right_comm (y+t) b t]
  rw [hres,hres,hs _ ht y z hz,he.deriv]
  ring

end PrimePeriod
