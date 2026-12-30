-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Mathlib
public import PrimePeriod.ConvergeScalar
public import PrimePeriod.ConvergeBounds

@[expose] public section
noncomputable section

namespace PrimePeriod.Converge
open Set Metric Filter Topology
open scoped NNReal


/-! Assemble the scalar implicit germ, the Wiener lift and the analytic
bounds. All three conclusions use the same strip, step domain and radius. -/

open Evaluation

def liftedM (a : ℝ) {ρ : ℝ} (hρ : 0 < ρ) (P : Arguments → B) : Multiplier :=
  fun t => product hρ (P (t-a,0,0))

def liftedN (a : ℝ) (N G : Arguments → B) : Nonlinearity :=
  fun t s w => (N (t-a,s,w), G (t-a,s,w))

variable {L : PrimePeriod.Edge} {lam a ρ r₀ r₁ r₂ : ℝ}
    {P N G : Arguments → B} {b f g : Scalar}

lemma mean_nonzero (hρ : 0 < ρ) {v : B} (u : ℝ → ℝ) (hc : Continuous u)
    (hp : ∀ y, 0 < u y) (he : ∀ y : ℝ, evaluator ρ y v = (u y : ℂ)) : v 0 ≠ 0 := by
  have hh := intervalIntegral.intervalIntegral_pos_of_pos
    (hc.intervalIntegrable 0 period) hp periodPositive.out
  have hh' : ((∫ y in (0:ℝ)..period, u y : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hh.ne'
  have he' := extract_coeff hρ v 0
  simp only [unweight, Int.cast_zero, abs_zero, Complex.ofReal_zero, mul_zero, Complex.exp_zero,
    mul_one, neg_zero, AddCircle.fourier_zero, he, one_mul, intervalIntegral.integral_ofReal] at he'
  rw [he']
  exact smul_ne_zero (one_div_ne_zero periodPositive.out.ne') hh'

lemma beta_eval (hρ : 0 < ρ) (hb : Lifted ρ r₀ b P) {t : ℝ} (ht : |t-a| < r₀)
    (y : ℝ) : evaluator ρ y (P ((t:ℂ)-a,0,0)) = (b (y,coords (t-a) 0 0 0) : ℂ) := by
  have hq := hb.real_eval (((t-a:ℝ):ℂ),((0:ℝ):ℂ),(0:State))
    (by simpa [Prod.norm_def, ← Complex.ofReal_sub] using ht) y _
    (at_coords (u := 0) (p := 0) hρ (by simp) (by simp))
  simpa using hq

lemma lifted_flat (hρ : 0 < ρ) (he : ScalarChart L lam a b f g)
    (hf : Lifted ρ r₁ f N) (hg : Lifted ρ r₂ g G) :
    ∀ᶠ t : ℝ in 𝓝 a, Flat (liftedN a N G) t := by
  have hc : Tendsto (fun t : ℝ => t - a) (𝓝 a) (𝓝 0) := by
    rw [← sub_self a]
    exact (continuous_id.sub continuous_const : Continuous (fun t : ℝ => t - a)).tendsto a
  have hq : Tendsto (fun t : ℝ => (((t-a:ℝ):ℂ),(0:ℂ),(0:State))) (𝓝 a) (𝓝 0) := by
    have h' := (Complex.continuous_ofReal.tendsto 0).comp hc
    rw [Complex.ofReal_zero] at h'
    exact h'.prodMk_nhds tendsto_const_nhds
  filter_upwards [hc.eventually he.flat, hq.eventually hf.hol.eventually_analyticAt,
    hq.eventually hg.hol.eventually_analyticAt, hc.eventually (ball_mem_nhds 0 hf.radius),
    hc.eventually (ball_mem_nhds 0 hg.radius)] with t ht h₁ h₂ hr hs
  have f₁ := hf.flat hρ (by simpa [mem_ball_zero_iff] using hr : |t-a| < r₁) h₁ ht.1
  have f₂ := hg.flat hρ (by simpa [mem_ball_zero_iff] using hs : |t-a| < r₂) h₂ ht.2
  rw [Complex.ofReal_sub] at f₁ f₂
  refine ⟨Prod.ext f₁.1 f₂.1, ?_⟩
  exact f₁.2.prodMk f₂.2

lemma lifted_hol (a : ℝ) (hf : AnalyticAt ℂ N 0) (hg : AnalyticAt ℂ G 0) :
    AnalyticAt ℂ (total (liftedN a N G)) (a,0,0) := by
  let q := fun x : Arguments => (x.1 - (a:ℂ),x.2)
  have hq : AnalyticAt ℂ q (a,0,0) :=
    (analyticAt_fst.fun_sub analyticAt_const).prod analyticAt_snd
  exact (hf.prod hg).comp_of_eq hq (by simp)

lemma lifted_mean (hρ : 0 < ρ) (he : ScalarChart L lam a b f g)
    (hb : Lifted ρ r₀ b P) : liftedM a hρ P a unitMode 0 ≠ 0 := by
  rw [liftedM, product_unit hρ]
  have hc : Continuous (fun y => b (y,(0:Vars))) :=
    continuous_iff_continuousAt.mpr fun y => (he.inv.analytic y).continuousAt.comp
      (f := fun z => (z,0)) (continuousAt_id.prodMk_nhds continuousAt_const)
  apply mean_nonzero hρ _ hc he.pos
  intro y
  simpa [coords_zero] using beta_eval (a := a) (t := a) hρ hb (by simpa using hb.radius) y

lemma lifted_realization (hρ : 0 < ρ) (he : ScalarChart L lam a b f g)
    (hb : Lifted ρ r₀ b P) (hf : Lifted ρ r₁ f N) (hg : Lifted ρ r₂ g G) :
    ∃ d : ℝ, 0 < d ∧ ∀ S : ℝ, S < d → ∀ I : Set ℝ, (∀ t ∈ I, |t-a| < d) →
      EdgeRealization L (curvature L) lam ρ S I (liftedM a hρ P) (liftedN a N G) := by
  obtain ⟨r,hr,hlaw⟩ := Metric.eventually_nhds_iff.mp he.law
  let d := min (min r₀ r₁) (min r₂ r)
  have hd : 0 < d := lt_min (lt_min hb.radius hf.radius) (lt_min hg.radius hr)
  refine ⟨d,hd,?_⟩
  intro S hS I hI
  refine ⟨hρ, ?_⟩
  intro t ht
  have ht' := hI t ht
  have ht₀ := (lt_min_iff.mp (lt_min_iff.mp ht').1).1
  have hβ := beta_eval hρ hb ht₀
  constructor
  · intro v y
    have hx : AtPhase ρ y (((t-a:ℝ):ℂ),((0:ℝ):ℂ),(0:State)) (coords (t-a) 0 0 0) :=
      at_coords hρ (by simp) (by simp)
    have hx' : ‖coords (t-a) 0 0 0‖ < r :=
      (hx.norm_le hρ).trans_lt (by simpa [Prod.norm_def, ← Complex.ofReal_sub] using (lt_min_iff.mp
        (lt_min_iff.mp ht').2).2)
    have hk := (hlaw (show dist (coords (t-a) 0 0 0) 0 < r by simpa using hx') y).1
    change curvature L y (a+(t-a)) * b (y,coords (t-a) 0 0 0) = 1 at hk
    rw [add_sub_cancel] at hk
    rw [phase_eq hρ, phase_eq hρ, liftedM, eval_product hρ, hβ, ← mul_assoc,
      ← Complex.ofReal_mul, hk, Complex.ofReal_one, one_mul]
  intro s hs w hw hu hp
  let q : Arguments := ((t:ℂ)-a,s,w)
  let x := fun y => coords (t-a) s (readPhase ρ w.1 y) (readPhase ρ w.2 y)
  have hq : ‖q‖ < d := by
    simp only [q, Prod.norm_def, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
    exact max_lt ht' (max_lt (hs.trans_lt hS) (hw.trans_lt hS))
  have hqr := lt_min_iff.mp hq
  have hy (y : ℝ) : AtPhase ρ y q (x y) := by
    unfold q x
    rw [← Complex.ofReal_sub]
    apply at_coords hρ
    · rw [← phase_eq hρ]
      apply Complex.ext <;> simp [readPhase, hu y]
    · rw [← phase_eq hρ]
      apply Complex.ext <;> simp [readPhase, hp y]
  have ef (y : ℝ) := hf.real_eval q (lt_min_iff.mp hqr.1).2 y _ (hy y)
  have eg (y : ℝ) := hg.real_eval q (lt_min_iff.mp hqr.2).1 y _ (hy y)
  refine ⟨fun y => ?_, fun y => ?_, ?_⟩
  · change (phase ρ (N q) y).im = 0
    rw [phase_eq hρ, ef, Complex.ofReal_im]
  · change (phase ρ (G q) y).im = 0
    rw [phase_eq hρ, eg, Complex.ofReal_im]
  intro y
  have hxy : dist (x y) 0 < r := by
    rw [dist_zero_right]
    exact ((hy y).norm_le hρ).trans_lt (lt_min_iff.mp hqr.2).2
  have hl := hlaw hxy y
  let u := readPhase ρ w.1 y
  let p := readPhase ρ w.2 y
  let D := b (y,coords (t-a) 0 0 0) * p + f (y,x y)
  have law' : p = momentumAt L lam y (a+(t-a)) s u D ∧
      g (y,x y) = forceAt L lam y (a+(t-a)) s u D := hl.2
  rw [add_sub_cancel] at law'
  have hf' : readPhase ρ (liftedM a hρ P t w.2 + N q) y = D := by
    rw [readPhase, phase_eq hρ, map_add, liftedM, eval_product hρ, hβ, ef,
      ← phase_eq hρ, Complex.add_re, Complex.re_ofReal_mul, Complex.ofReal_re]
    rfl
  have hg' : readPhase ρ (G q) y = g (y,x y) := by
    rw [readPhase, phase_eq hρ, eg, Complex.ofReal_re]
  change p = momentumAt L lam y t s u (readPhase ρ (liftedM a hρ P t w.2 + N q) y) ∧
    readPhase ρ (G q) y = forceAt L lam y t s u (readPhase ρ (liftedM a hρ P t w.2 + N q) y)
  rw [hf', hg']
  exact law'

/-- The local analytic data required by joint_solution. The neighborhood can
be chosen arbitrarily small. The multiplier is convolution by the lift of 1/k. -/
def Realized (L : PrimePeriod.Edge) (lam a : ℝ) (U : Set ℂ)
    (ρ R : ℝ) (M : Multiplier) (F : Nonlinearity) : Prop :=
  IsOpen U ∧ (a:ℂ) ∈ U ∧
  (∃ m μ H : ℝ, EdgeBounds U M F m μ H R) ∧ TaylorRule U F (taylorJet F) ∧
  EdgeRealization L (curvature L) lam ρ R (Complex.ofReal ⁻¹' U) M F

theorem ScalarChart.realizeWithin (he : ScalarChart L lam a b f g)
    {A : Set ℂ} (hA : IsOpen A) (haA : (a:ℂ) ∈ A) :
    ∃ r > (0:ℝ), ∀ ρ : ℝ, ∀ hρ : 0 < ρ, ρ ≤ r →
    ∃ U R, U ⊆ A ∧ Realized L lam a U ρ R (liftedM a hρ (liftScalar hρ b))
      (liftedN a (liftScalar hρ f) (liftScalar hρ g)) := by
  obtain ⟨r₀,h₀,hb⟩ := lift_analytic he.inv
  obtain ⟨r₁,h₁,hf⟩ := lift_analytic he.fst
  obtain ⟨r₂,h₂,hg⟩ := lift_analytic he.snd
  refine ⟨min r₀ (min r₁ r₂), by positivity, ?_⟩
  intro ρ hρ hs
  obtain ⟨_,hb'⟩ := hb ρ hρ (le_min_iff.mp hs).1
  obtain ⟨_,hf'⟩ := hf ρ hρ (le_min_iff.mp (le_min_iff.mp hs).2).1
  obtain ⟨_,hg'⟩ := hg ρ hρ (le_min_iff.mp (le_min_iff.mp hs).2).2
  have hm : AnalyticAt ℂ (liftedM a hρ (liftScalar hρ b)) (a:ℂ) := by
    let q := fun z : ℂ => (z - (a:ℂ), (0:ℂ), (0:State))
    have hq : AnalyticAt ℂ q (a:ℂ) := (analyticAt_id.fun_sub analyticAt_const).prod analyticAt_const
    exact ((product hρ).analyticAt _).comp (hb'.hol.comp_of_eq hq (by simp))
  obtain ⟨U,hU,ha,hJ,m,μ,H,R,hB⟩ := realize_bounds (lifted_hol a hf'.hol hg'.hol)
    (lifted_flat hρ he hf' hg') hm (lifted_mean hρ he hb')
  obtain ⟨d,hd,hD⟩ := lifted_realization hρ he hb' hf' hg'
  let V := U ∩ (ball (a:ℂ) d ∩ A)
  have hv : V ⊆ U := inter_subset_left
  have hv' : IsOpen V := hU.inter (isOpen_ball.inter hA)
  have hR : 0 < min R (d/2) := lt_min hB.Rpos (half_pos hd)
  refine ⟨V, min R (d/2), fun _ ht => ht.2.2, hv', ⟨ha,mem_ball_self hd,haA⟩, ⟨m,μ,H,hB.shrink hv hR (min_le_left _ _)⟩,
    hJ V hv' hv, hD _ ?_ _ ?_⟩
  · exact lt_of_le_of_lt (min_le_right _ _) (half_lt_self hd)
  intro t ht
  have ht' : (t:ℂ) ∈ V := ht
  simpa [mem_ball, Complex.isometry_ofReal.dist_eq, Real.dist_eq] using ht'.2.1

theorem ScalarChart.realize (he : ScalarChart L lam a b f g) :
    ∃ r > (0:ℝ), ∀ ρ : ℝ, ∀ hρ : 0 < ρ, ρ ≤ r →
    ∃ U R, Realized L lam a U ρ R (liftedM a hρ (liftScalar hρ b))
      (liftedN a (liftScalar hρ f) (liftScalar hρ g)) := by
  obtain ⟨r,hr,h⟩ := he.realizeWithin isOpen_univ (mem_univ _)
  refine ⟨r,hr,?_⟩
  intro ρ hρ hs
  obtain ⟨U,R,_,hu⟩ := h ρ hρ hs
  exact ⟨U,R,hu⟩

end PrimePeriod.Converge
