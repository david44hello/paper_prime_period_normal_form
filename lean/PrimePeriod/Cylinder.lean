-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import PrimePeriod.Uniform
public import PrimePeriod.Action
@[expose] public section
noncomputable section
open Set Filter Topology
namespace PrimePeriod

/-- Periodic local properties near the zero section hold on a uniform tube about one step. -/
theorem tube {t₀ : ℝ} (P : ℝ → ℝ → ℝ → ℝ → Prop)
    (hper : ∀ t d z, Function.Periodic (fun y ↦ P y d z t) (2*Real.pi))
    (hP : ∀ y, ∀ᶠ x : ℝ × ℝ × ℝ × ℝ in 𝓝 (y,0,0,t₀), P x.1 x.2.1 x.2.2.1 x.2.2.2) :
    ∃ r > 0, ∀ y d z t, |d| < r → |z| < r → |t - t₀| < r → P y d z t := by
  let Q := fun (_ : ℝ) y r ↦ ∀ d z t, |d| < r → |z| < r → |t - t₀| < r → P y d z t
  have hp : ∀ s r, Function.Periodic (fun y ↦ Q s y r) (2*Real.pi) := by
    intro s r y
    apply propext
    constructor <;> intro h d z t hd hz ht
    · exact (hper t d z y).mp (h d z t hd hz ht)
    · exact (hper t d z y).mpr (h d z t hd hz ht)
  have hm : ∀ s y a b, 0 < a → a ≤ b → Q s y b → Q s y a :=
    fun _ _ _ _ _ hab h d z t hd hz ht ↦ h d z t (hd.trans_le hab) (hz.trans_le hab)
      (ht.trans_le hab)
  have hl : ∀ s ∈ ({t₀} : Set ℝ), ∀ y, ∃ r > 0,
      ∀ᶠ v : ℝ × ℝ in 𝓝 (s,y), Q v.1 v.2 r := by
    intro s _ y
    obtain ⟨r,hr,hy⟩ := Metric.eventually_nhds_iff_ball.mp (hP y)
    refine ⟨r,hr,?_⟩
    filter_upwards [(continuous_snd.tendsto (s,y)) (Metric.ball_mem_nhds y hr)] with v hv
    intro d z t hd hz ht
    apply hy (v.2,d,z,t)
    simp only [Metric.mem_ball, Prod.dist_eq, max_lt_iff, Real.dist_eq, sub_zero] at hv ⊢
    exact ⟨hv,hd,hz,ht⟩
  obtain ⟨r,hr,hu⟩ := phase_uniform isCompact_singleton Q hp hm hl
  exact ⟨r,hr,hu _ (mem_singleton _)⟩

def delta (W : Vertex) (μ y d z t : ℝ) :=
  W (y+t+d) (amp μ z d) t - W y z t

def residual (L : Edge) (a W : Vertex) (μ : ℝ) : Edge :=
  fun y d z t ↦ transformed L a μ y d z t - delta W μ y d z t

def flipEdge (B : Edge) (v : ℝ × ℝ × ℝ × ℝ) : ℝ :=
  B v.2.1 v.1 v.2.2.1 v.2.2.2

def slope (B : Edge) (y z t : ℝ) := deriv (fun d ↦ B y d z t) 0

theorem slope_analytic {B : Edge} {y z t : ℝ}
    (h : AnalyticAt ℝ (edgeMap B) (y,0,z,t)) :
    AnalyticAt ℝ (vertexMap (slope B)) (y,z,t) := by
  let g := fun v : ℝ × ℝ × ℝ ↦ (v.1,(0 : ℝ),v.2.1,v.2.2)
  have hg : AnalyticAt ℝ g (y,z,t) :=
    analyticAt_fst.prod (analyticAt_const.prod analyticAt_snd)
  let e : ℝ × ℝ × ℝ × ℝ := (0,1,0,0)
  have ha : AnalyticAt ℝ (fun v ↦ fderiv ℝ (edgeMap B) (g v) e) (y,z,t) :=
    ((ContinuousLinearMap.apply ℝ ℝ e).analyticAt _).comp (h.fderiv.comp (f := g) (x := (y,z,t)) hg)
  apply ha.congr
  filter_upwards [hg.continuousAt.eventually h.eventually_analyticAt] with v hv
  have hl : HasDerivAt (fun d : ℝ ↦ (v.1,d,v.2.1,v.2.2)) e 0 := by
    exact (hasDerivAt_const 0 v.1).prodMk
      ((hasDerivAt_id' (0 : ℝ)).prodMk (hasDerivAt_const 0 v.2))
  exact (hv.differentiableAt.hasFDerivAt.comp_hasDerivAt 0 hl).deriv.symm

end PrimePeriod
