-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import PrimePeriod.Square
public import PrimePeriod.Correct
public import PrimePeriod.Period
@[expose] public section
noncomputable section
open Filter Topology Set
namespace PrimePeriod

structure Diagonal (B : Edge) (U : Set ℝ) (R : ℝ) : Prop where
  openSet : IsOpen U
  pos : 0 < R
  analytic : ∀ t ∈ U, ∀ y d z, |d| < R → |z| < R → AnalyticAt ℝ (edgeMap B) (y,d,z,t)
  periodic : ∀ t ∈ U, ∀ d z, |d| < R → |z| < R →
    Function.Periodic (fun y ↦ B y d z t) (2*Real.pi)
  diagonal : ∀ t ∈ U, ∀ y z, |z| < R → B y 0 z t = 0
  shift : ∀ t ∈ U, ∀ y z, |z| < R → slope B (y+t) z t = slope B y z t
  base : ∀ t ∈ U, ∀ y, slope B y 0 t = 0
  concave : ∀ t ∈ U, ∀ y, iteratedDeriv 2 (fun d ↦ B y d 0 t) 0 < 0

variable {B : Edge} {U : Set ℝ} {R t z μ : ℝ}

theorem Diagonal.slope_eq (h : Diagonal B U R) (ht : t ∈ U) (hz : |z| < R) (y : ℝ) :
    slope B y z t = slope B 0 z t := by
  have hreg : ∀ u ∈ U, ∀ x : ℝ, ContinuousAt (vertexMap (slope B)) (x,z,u) :=
    fun u hu x ↦ (slope_analytic (h.analytic _ hu x 0 z (by simpa using h.pos) hz)).continuousAt
  apply shift_constant h.openSet (fun u x ↦ slope B x z u) _ _ _ _ t ht y
  · exact fun u hu x ↦ (hreg u hu x).comp (f := fun w ↦ (x,z,w)) (by fun_prop)
  · intro u hu
    exact continuous_iff_continuousAt.mpr fun x ↦
      (hreg u hu x).comp (f := fun v ↦ (v,z,u)) (by fun_prop)
  · intro u hu x
    have he : (fun d ↦ B (x+2*Real.pi) d z u) =ᶠ[𝓝 0] fun d ↦ B x d z u := by
      filter_upwards [Metric.ball_mem_nhds (0:ℝ) h.pos] with d hd
      exact h.periodic u hu d z (by simpa [Metric.mem_ball, Real.dist_eq] using hd) hz x
    exact he.deriv_eq
  · exact fun u hu x ↦ h.shift _ hu x z hz

def linearRatio (B : Edge) (t z : ℝ) :=
  quotient (fun p : ℝ × ℝ ↦ slope B 0 p.1 p.2) (z,t)

def correction (B : Edge) (μ : ℝ) : Vertex :=
  fun _ z t ↦ correct (linearRatio B) μ t z

theorem Diagonal.slope_ratio (h : Diagonal B U R) (ht : t ∈ U) (hz : |z| < R) (y : ℝ) :
    z * linearRatio B t z = slope B y z t := by
  rw [h.slope_eq ht hz y]
  exact quotient_mul (f := fun p : ℝ × ℝ ↦ slope B 0 p.1 p.2) (z,t) (h.base t ht 0)

theorem Diagonal.ratio_analytic (h : Diagonal B U R) (ht : t ∈ U) :
    AnalyticAt ℝ (fun p : ℝ × ℝ ↦ linearRatio B p.1 p.2) (t,0) := by
  let f := fun p : ℝ × ℝ ↦ slope B 0 p.1 p.2
  have h0 : |(0:ℝ)| < R := by simpa using h.pos
  have hs := slope_analytic (h.analytic t ht 0 0 0 h0 h0)
  have hf : AnalyticAt ℝ f (0,t) :=
    hs.comp_of_eq (analyticAt_const (v := (0:ℝ)) |>.prod analyticAt_id) rfl
  have hq := quotient_analytic hf ((eventually_mem_set.mpr (h.openSet.mem_nhds ht)).mono
    fun u hu ↦ h.base u hu 0)
  exact hq.comp_of_eq (analyticAt_snd.prod analyticAt_fst) rfl

def corrected (B : Edge) (μ : ℝ) : Edge :=
  fun y d z t ↦ B y d z t - delta (correction B μ) μ y d z t

theorem corrected_zero (B : Edge) (μ y t : ℝ) :
    (fun d ↦ corrected B μ y d 0 t) = fun d ↦ B y d 0 t := by
  funext d
  simp [corrected,delta,correction,amp]

theorem Diagonal.kill_linear (h : Diagonal B U R) (ht : t ∈ U) (hμ : μ ≠ 0)
    {r : ℝ} (hr : r ≤ R) (hz : |z| < r)
    (hc : ∀ x, |x| < r → ContinuousAt (linearRatio B t) x) (y : ℝ) :
    slope (corrected B μ) y z t = 0 := by
  have h0 : |(0:ℝ)| < R := by simpa using h.pos
  have hb : DifferentiableAt ℝ (fun d ↦ B y d z t) 0 :=
    (h.analytic t ht y 0 z h0 (hz.trans_le hr)).differentiableAt.comp 0
      (g := edgeMap B) (f := fun d ↦ (y,d,z,t)) (by fun_prop)
  have h1 := (correct_derivative _ μ t z hμ hz hc).sub_const (correct (linearRatio B) μ t z)
  rw [h.slope_ratio ht (hz.trans_le hr) y] at h1
  have hh := hb.hasDerivAt.sub h1
  change deriv (fun d ↦ B y d z t -
    (correct (linearRatio B) μ t (z * Real.exp (μ*d)) - correct (linearRatio B) μ t z)) 0 = 0
  exact hh.deriv.trans (sub_self _)


def addCorrection (W : Vertex) (B : Edge) (μ : ℝ) : Vertex :=
  fun y z t ↦ W y z t + correction B μ y z t

theorem residual_add (L : Edge) (a W : Vertex) (μ : ℝ) :
    residual L a (addCorrection W (residual L a W μ) μ) μ =
      corrected (residual L a W μ) μ := by
  funext y d z t
  unfold corrected residual addCorrection delta
  ring

theorem small_bound {t : ℝ} (hU : U ∈ 𝓝 t) (hR : 0 < R)
    (p : ℝ × ℝ → Prop) (hp : ∀ᶠ x in 𝓝 (t, (0 : ℝ)), p x)
    (μ : ℝ) :
    ∃ r > 0, r ≤ R ∧ Metric.ball t r ⊆ U ∧ ∀ u ∈ Metric.ball t r,
      ∀ z, |z| < r → p (u,z) ∧ ∀ d, |d| < r → p (u, amp μ z d) := by
  let f := fun x : ℝ × ℝ × ℝ ↦ (x.1,amp μ x.2.1 x.2.2)
  have hc : Continuous f := by unfold f amp; fun_prop
  have hc0 : Tendsto f (𝓝 (t,0,0)) (𝓝 (t,0)) := by
    simpa only [f,amp,zero_mul] using hc.tendsto (t,0,0)
  have hx : ∀ᶠ x : ℝ × ℝ × ℝ in 𝓝 (t,0,0), p (f x) ∧ x.1 ∈ U :=
    (hc0.eventually hp).and ((continuous_fst.tendsto (t,((0,0):ℝ × ℝ))) hU)
  obtain ⟨ε,hε,hball⟩ := Metric.eventually_nhds_iff_ball.mp hx
  let r := min ε R
  have hr : 0 < r := lt_min hε hR
  have hh : ∀ u ∈ Metric.ball t r, ∀ z, |z| < r → ∀ d, |d| < r →
      p (u,amp μ z d) ∧ u ∈ U := by
    intro u hu z hz d hd
    apply hball (u,z,d)
    simp only [Metric.mem_ball, Prod.dist_eq, max_lt_iff, Real.dist_eq,sub_zero] at hu ⊢
    exact ⟨(lt_min_iff.mp hu).1, (lt_min_iff.mp hz).1, (lt_min_iff.mp hd).1⟩
  have h0 : |(0:ℝ)| < r := by simpa using hr
  refine ⟨r,hr,min_le_right _ _,fun u hu ↦ (hh u hu 0 h0 0 h0).2,?_⟩
  intro u hu z hz
  exact ⟨by simpa [amp] using (hh u hu z hz 0 h0).1, fun d hd ↦ (hh u hu z hz d hd).1⟩

private theorem correction_reg {c : ℝ → ℝ → ℝ} {μ y d z t : ℝ}
    (hc : AnalyticAt ℝ (fun p : ℝ × ℝ ↦ correct c μ p.1 p.2) (t,z))
    (hd : AnalyticAt ℝ (fun p : ℝ × ℝ ↦ correct c μ p.1 p.2) (t,amp μ z d)) :
    AnalyticAt ℝ (fun p : ℝ × ℝ × ℝ × ℝ ↦
      correct c μ p.2.2.2 (amp μ p.2.2.1 p.2.1) - correct c μ p.2.2.2 p.2.2.1) (y,d,z,t) := by
  have h2 : AnalyticAt ℝ (fun p : ℝ × ℝ × ℝ × ℝ ↦ p.2) (y,d,z,t) := analyticAt_snd
  have h3 := analyticAt_snd.comp h2
  have ht := analyticAt_snd.comp h3
  have hz := analyticAt_fst.comp h3
  have ha := hz.mul (((analyticAt_const (v := μ)).mul (analyticAt_fst.comp h2)).rexp)
  exact (hd.comp_of_eq (ht.prod ha) rfl).sub (hc.comp_of_eq (ht.prod hz) rfl)

theorem Diagonal.flatten (h : Diagonal B U R) (ht : t ∈ U) (hμ : μ ≠ 0) :
    ∃ r > 0, r ≤ R ∧ Metric.ball t r ⊆ U ∧ Flat (corrected B μ) (Metric.ball t r) r ∧
      ∀ u ∈ Metric.ball t r, ∀ y z : ℝ, |z| < r →
        AnalyticAt ℝ (vertexMap (correction B μ)) (y,z,u) := by
  let c := linearRatio B
  have hca : AnalyticAt ℝ (fun p : ℝ × ℝ ↦ c p.1 p.2) (t,0) := h.ratio_analytic ht
  obtain ⟨r,hr,hR,hU,hp⟩ := small_bound (h.openSet.mem_nhds ht) h.pos _
    (hca.eventually_analyticAt.and (correct_analytic c μ t hca).eventually_analyticAt) μ
  refine ⟨r,hr,hR,hU,⟨Metric.isOpen_ball,hr,?_,?_,?_,?_,?_⟩,?_⟩
  · intro u hu y d z hd hz
    have ha := h.analytic _ (hU hu) y d z (hd.trans_le hR) (hz.trans_le hR)
    exact ha.sub (correction_reg (y := y) (hp u hu z hz).1.2 ((hp u hu z hz).2 d hd).2)
  · intro u hu d z hd hz y
    exact congrArg (fun v ↦ v - (correct c μ u (amp μ z d) - correct c μ u z))
      (h.periodic _ (hU hu) d z (hd.trans_le hR) (hz.trans_le hR) y)
  · intro u hu y z hz
    simp [corrected,delta,correction,amp,h.diagonal _ (hU hu) y z (hz.trans_le hR)]
  · intro u hu y z hz
    exact h.kill_linear (hU hu) hμ hR hz
      (fun x hx ↦ (hp u hu x hx).1.1.curry_right.continuousAt) y
  · intro u hu y
    rw [corrected_zero]
    exact h.concave _ (hU hu) y
  · intro u hu y z hz
    have hs : AnalyticAt ℝ (fun v : ℝ × ℝ × ℝ ↦ v.2) (y,z,u) := analyticAt_snd
    exact (hp u hu z hz).1.2.comp_of_eq ((analyticAt_snd.comp hs).prod
      (analyticAt_fst.comp hs)) rfl

end PrimePeriod
