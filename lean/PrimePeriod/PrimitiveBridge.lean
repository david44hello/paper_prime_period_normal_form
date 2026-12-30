-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import PrimePeriod.Primitive
public import PrimePeriod.Passage
public import PrimePeriod.Tests

@[expose] public section

/-!
# From tested rational steps to the two inputs of Passage

`approached_inputs` keeps the witnesses of `PrimePeriod.Approached` and proves
`Passage.Sampling` and `Passage.Primitive` for all their initial phases.
`passage_inputs` works on an existing grid with `ReducedSteps`. The wrapper
`passage` applies the resulting proof to the effective-action limit.
-/

noncomputable section
namespace PrimePeriod.Primitive.Bridge

open Function Filter Finset
open scoped Topology Fin.CommRing ENNReal

variable {G : Passage.Grid} {f : ℝ → ℝ}

/-- Each grid comes from rational steps approaching a reduced limiting step
from above. The varying denominators are Q n + 1 in the Passage convention. -/
structure ReducedSteps (G : Passage.Grid) : Prop where
  base : ∃ p : ℕ, p.Coprime G.q₀ ∧ G.t₀ = 2 * Real.pi * p / G.q₀
  large : Tendsto (fun n => G.Q n + 1) atTop atTop
  steps : ∀ᶠ n in atTop, G.t₀ < G.t n ∧ ∃ p : ℕ,
    p.Coprime (G.Q n + 1) ∧ G.t n = 2 * Real.pi * p / ((G.Q n + 1 : ℕ) : ℝ)
  bounded : ∃ K : ℝ, ∀ᶠ n in atTop, ((G.Q n + 1 : ℕ) : ℝ) * (G.t n - G.t₀) ≤ K

theorem ReducedSteps.closed (h : ReducedSteps G) :
    ∀ᶠ n in atTop, G.t₀ < G.t n ∧ Closes (G.Q n + 1) (G.t n) := by
  filter_upwards [h.steps] with n hn
  obtain ⟨hlt, p, _, he⟩ := hn
  exact ⟨hlt, he.symm ▸ closes_rat (Nat.succ_pos _) p⟩

/-- Periodic extension of a row to integer sites. -/
def liftRow (G : Passage.Grid) (a : G.Row) (n : ℕ) (i : ℤ) : ℝ :=
  a n (i : Fin (G.Q n + 1))

theorem lift_periodic (a : G.Row) (n : ℕ) :
    Periodic (liftRow G a n) ((G.Q n + 1 : ℕ) : ℤ) := by
  intro i
  simp only [liftRow, Int.cast_add, Int.cast_natCast, Fin.natCast_self, add_zero]

theorem lift_forward (a : G.Row) (n : ℕ) (i : ℤ) :
    forward (G.ν n) (liftRow G a n) i = liftRow G (G.fwd a) n i := by
  simp only [liftRow, forward, Passage.Grid.fwd, Int.cast_add, Int.cast_one, finRotate_apply]

theorem lift_backward (a : G.Row) (n : ℕ) (i : ℤ) :
    backward (G.ν n) (liftRow G a n) i = liftRow G (G.bwd a) n i := by
  simp only [liftRow, backward, Passage.Grid.bwd, Int.cast_sub, Int.cast_one,
    finRotate_symm_apply]

theorem lift_site (a : G.Row) (n : ℕ) (i : G.Site n) : liftRow G a n i.val = a n i := by
  simp only [liftRow, Int.cast_natCast, Fin.cast_val_eq_self]

theorem sample_site (f : ℝ → ℝ) (n : ℕ) (i : G.Site n) :
    sample (G.t n) G.y f i.val = f (G.phase n i) := by
  simp only [sample, Int.cast_natCast, Passage.Grid.phase]

theorem mean_eq (a : G.Row) (n : ℕ) :
    cyclicMean (G.Q n + 1) (liftRow G a n) = G.mean a n := by
  simp only [cyclicMean, block, mean, zero_add, Passage.Grid.mean,
    ← Fin.sum_univ_eq_sum_range, lift_site]

theorem sample_mean_eq (G : Passage.Grid) (f : ℝ → ℝ) (n : ℕ) :
    cyclicMean (G.Q n + 1) (sample (G.t n) G.y f) =
      G.mean (fun m i => f (G.phase m i)) n := by
  simp only [cyclicMean, block, mean, zero_add, Passage.Grid.mean,
    ← Fin.sum_univ_eq_sum_range, sample_site]

theorem sampling (h : ReducedSteps G) : Passage.Sampling G := by
  intro f hf hp
  obtain ⟨p, _, he⟩ := h.base
  have hs : Closes G.q₀ G.t₀ := he.symm ▸ closes_rat G.hq p
  obtain ⟨K, hK⟩ := h.bounded
  have hm := sampled_mean_tendsto G.hq hs hf hp h.large hK h.closed
  simpa only [sample_mean_eq, circleMean, Passage.circleMean, Nat.cast_ofNat] using hm.tendsto_at G.y

/-! ## Analyticity of a real primitive -/

open FormalMultilinearSeries

/-- Integrate the Taylor coefficients. We adjust the constant separately. -/
def integrated (p : FormalMultilinearSeries ℝ ℝ ℝ) : FormalMultilinearSeries ℝ ℝ ℝ :=
  ofScalars ℝ (fun n => p.coeff (n - 1) / n)

theorem integrated_radius (p : FormalMultilinearSeries ℝ ℝ ℝ) :
    p.radius ≤ (integrated p).radius := by
  rw [← (integrated p).radius_shift]
  apply radius_le_of_le
  intro n
  rw [FormalMultilinearSeries.shift, ContinuousMultilinearMap.curryRight_norm,
    integrated, ofScalars_norm, Nat.succ_sub_one, norm_div, Nat.cast_succ,
    Real.norm_of_nonneg (by positivity : (0 : ℝ) ≤ n + 1), norm_apply_eq_norm_coef]
  exact div_le_self (norm_nonneg _) (by simp)

theorem integrated_coeff (p : FormalMultilinearSeries ℝ ℝ ℝ) (n : ℕ) :
    (n + 1) • (integrated p).coeff (n + 1) = p.coeff n := by
  simp only [integrated, coeff_ofScalars, Nat.add_sub_cancel, nsmul_eq_mul]
  exact mul_div_cancel₀ _ (by positivity)

theorem integrated_deriv {p : FormalMultilinearSeries ℝ ℝ ℝ}
    {x z : ℝ} {R : ℝ≥0∞} (hf : HasFPowerSeriesOnBall f p x R)
    (hz : z ∈ Metric.eball x R) :
    HasDerivAt (fun u => (integrated p).sum (u - x)) (f z) z := by
  have hnorm : ‖z - x‖ₑ < (integrated p).radius := by
    rw [Metric.mem_eball, eDist_eq_eNorm_sub] at hz
    exact hz.trans_le (hf.r_le.trans (integrated_radius p))
  have hd := (integrated p).hasDerivAt_sum hnorm
  have he : (∑' n, (z - x) ^ n • p.coeff n) = f z := by
    simpa only [apply_eq_pow_smul_coeff] using (hf.hasSum_sub hz).tsum_eq
  simp_rw [integrated_coeff, he] at hd
  exact hd.comp_sub_const z x

/-- A differentiable real function with analytic derivative is analytic. -/
theorem analytic_of_derivative {F : ℝ → ℝ} {x : ℝ}
    (hd : ∀ z, HasDerivAt F (f z) z) (hf : AnalyticAt ℝ f x) :
    AnalyticAt ℝ F x := by
  obtain ⟨p, R, hp⟩ := hf
  let A (z : ℝ) := (integrated p).sum (z - x) + (F x - (integrated p).sum 0)
  have ha : AnalyticAt ℝ A x := by
    have h0 := ((integrated p).hasFPowerSeriesOnBall
      (hp.r_pos.trans_le (hp.r_le.trans (integrated_radius p)))).analyticAt
    exact (h0.comp_of_eq (f := fun z => z - x) (x := x)
      (analyticAt_id.sub analyticAt_const) (sub_self _)).add analyticAt_const
  obtain ⟨d, hdpos, hball⟩ := Metric.mem_nhds_iff.mp (Metric.eball_mem_nhds x hp.r_pos)
  have hA (z : ℝ) (hz : z ∈ Metric.ball x d) : HasDerivAt A (f z) z :=
    (integrated_deriv hp (hball hz)).add_const _
  have he : Set.EqOn A F (Metric.ball x d) :=
    Metric.isOpen_ball.eqOn_of_deriv_eq (convex_ball x d).isPreconnected
      (fun z hz => (hA z hz).differentiableAt.differentiableWithinAt)
      (fun z _ => (hd z).differentiableAt.differentiableWithinAt)
      (fun z hz => (hA z hz).deriv.trans (hd z).deriv.symm)
      (Metric.mem_ball_self hdpos) (by simp [A])
  exact ha.congr (Filter.eventuallyEq_of_mem (Metric.ball_mem_nhds x hdpos) he)

theorem project_analytic {r : ℕ} (hr : 0 < r) (s : ℝ)
    (hf : ∀ x, AnalyticAt ℝ f x) (x : ℝ) : AnalyticAt ℝ (project r s f) x := by
  have h := Finset.analyticAt_fun_sum (f := fun (j : ℕ) (z : ℝ) => f (z + j * s))
    (c := x) (𝕜 := ℝ) (range r) (fun j _ =>
      (hf (x + j * s)).comp (f := fun z => z + j * s) (analyticAt_id.add analyticAt_const))
  exact h.div analyticAt_const (by positivity)

/-! ## The two orderings of the rational projection -/

theorem project_fixed {r : ℕ} {s : ℝ} (hr : 0 < r) (hp : Periodic f s) :
    project r s f = f := by
  funext x
  simp only [project, hp.nat_mul _ _, mean_const hr]

theorem project_comm (r : ℕ) (s t : ℝ) (f : ℝ → ℝ) :
    project r s (project r t f) = project r t (project r s f) := by
  funext x
  simp only [project, mean, ← sum_div]
  rw [sum_comm]
  simp only [add_right_comm x]

/-- Averaging in either order gives the same result. Each average fixes
the other by periodicity, including the shorter period given by Bézout. -/
theorem project_eq (h : ReducedSteps G) (hf : Periodic f (2 * Real.pi)) :
    project G.q₀ G.t₀ f = G.proj f := by
  obtain ⟨p, hpr, he⟩ := h.base
  have hs : Closes G.q₀ G.T := by
    simpa only [Passage.Grid.T, Nat.cast_ofNat, Nat.cast_one, mul_one] using closes_rat G.hq 1
  have h₁ : Periodic (project G.q₀ G.t₀ f) G.T := by
    rw [he]
    exact period_reduced G.hq hpr (project_step (closes_rat G.hq p) hf)
      (project_periodic hf _ _)
  have h₂ : Periodic (project G.q₀ G.T f) G.t₀ := by
    rw [he, show 2 * Real.pi * p / G.q₀ = p * G.T by unfold Passage.Grid.T; ring]
    exact (project_step hs hf).nat_mul p
  have e := project_comm G.q₀ G.T G.t₀ f
  rw [project_fixed G.hq h₁, project_fixed G.hq h₂] at e
  exact e

/-- Transfer a uniform finite-row difference estimate through the lift. -/
theorem lifted_errors {D : G.Row → G.Row} {a : G.Row}
    (hD : D = G.bwd ∨ D = G.fwd) (h : Passage.Close G (D a) f) (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ n in atTop,
      (∀ j : ℕ, j < G.Q n + 1 → |forward (G.ν n) (liftRow G a n) j -
        sample (G.t n) G.y f j| ≤ ε) ∨
      (∀ j : ℕ, j < G.Q n + 1 → |backward (G.ν n) (liftRow G a n) j -
        sample (G.t n) G.y f j| ≤ ε) := by
  filter_upwards [h ε hε] with n hn
  have aux (j : ℕ) (hj : j < G.Q n + 1) :
      |liftRow G (D a) n j - sample (G.t n) G.y f j| ≤ ε := by
    let i : G.Site n := ⟨j, hj⟩
    change |liftRow G (D a) n i.val - sample (G.t n) G.y f i.val| ≤ ε
    rw [lift_site, sample_site]
    exact (hn i).le
  rcases hD with rfl | rfl
  · right
    simpa only [lift_backward] using aux
  · left
    simpa only [lift_forward] using aux

theorem lifted_close {a : G.Row}
    (hu : TendstoUniformly (fun n i => liftRow G a n i -
      cyclicMean (G.Q n + 1) (liftRow G a n) - sample (G.t n) G.y f i)
      (fun _ => 0) atTop) : Passage.Close G (G.center a) f := by
  intro ε hε
  filter_upwards [Metric.tendstoUniformly_iff.mp hu ε hε] with n hn
  intro i
  simpa only [Real.dist_eq, zero_sub, abs_neg, lift_site, sample_site, mean_eq,
    Passage.Grid.center] using hn i.val

/-- Both orientations in the exact types used by the passage induction. -/
theorem primitive_passage (h : ReducedSteps G) : Passage.Primitive G := by
  intro D hD a f hm
  obtain ⟨p, hpr, he⟩ := h.base
  obtain ⟨K, hK⟩ := h.bounded
  obtain ⟨_, F, hper, hd, _, hu⟩ := lemma_4_1_reduced (y := fun _ => G.y)
    (a := liftRow G a) G.hq hpr he hm.reg.cont hm.reg.per h.large hK h.closed
    (Eventually.of_forall (lift_periodic a)) (lifted_errors hD hm.close)
  refine ⟨F, ⟨?_, hper⟩, lifted_close hu, ?_⟩
  · intro x
    exact analytic_of_derivative hd (project_analytic G.hq G.t₀ hm.reg.an x)
  · rw [← project_eq h hm.reg.per]
    exact hd

theorem passage_inputs (h : ReducedSteps G) : Passage.Sampling G ∧ Passage.Primitive G :=
  ⟨sampling h, primitive_passage h⟩

/-- Apply the induction directly to a reduced-step grid. -/
theorem all_degrees (h : ReducedSteps G) (J : Passage.Finite G) {M : ℝ → Passage.Edge}
    (hj : J.Stationary) (hc : Passage.TaylorLimit G J.L M)
    (hm : ∀ x, 0 < Passage.Edge.stiff (M x)) :
    ∃ z : ∀ k, J.Profile k, ∀ k, J.Laws M (fun j _ => z j) (z k) :=
  J.all_degrees (sampling h) (primitive_passage h) hj hc hm

/-- Lemma 4.2 with the two abstract sampling and primitive inputs discharged. -/
theorem passage (h : ReducedSteps G) (J : Passage.Finite G) {M : ℝ → Passage.Edge}
    {Q : ℝ → Passage.Motion → Passage.Quadratic}
    (hj : J.Stationary) (hc : Passage.TaylorLimit G J.L M) (ht : Passage.Template M Q) :
    ∃ U P V, Passage.Limits J U P V ∧ Passage.Solution G Q U P :=
  J.passage (sampling h) (primitive_passage h) hj hc ht

/-! ## Realization on the tested sequences  -/

/-- Preserve the step and anchor, translating positive cycle lengths into
the predecessor convention of `Passage.Grid`. -/
def gridOfSteps (y : ℝ) (p₀ : ℕ) {q₀ : ℕ} (hq₀ : 0 < q₀) (p q : ℕ → ℕ) :
    Passage.Grid where
  y := y
  Q n := q n - 1
  t n := step (p n) (q n)
  t₀ := step p₀ q₀
  q₀ := q₀
  hq := hq₀

theorem gridOfSteps_size (y : ℝ) (p₀ : ℕ) {q₀ : ℕ} (hq₀ : 0 < q₀)
    (p q : ℕ → ℕ) (n : ℕ) (h : 0 < q n) :
    (gridOfSteps y p₀ hq₀ p q).Q n + 1 = q n := Nat.sub_add_cancel h

/-- The arithmetic hypotheses suffice at every starting phase. -/
theorem reducedSteps_of_sequence {p₀ q₀ : ℕ} {p q : ℕ → ℕ} {K : ℝ}
    (hq₀ : 0 < q₀) (hcop : p₀.Coprime q₀) (hlarge : Tendsto q atTop atTop)
    (hseq : ∀ n, 0 < q n ∧ (p n).Coprime (q n) ∧ step p₀ q₀ < step (p n) (q n) ∧
      (q n : ℝ) * (step (p n) (q n) - step p₀ q₀) ≤ K) (y : ℝ) :
    ReducedSteps (gridOfSteps y p₀ hq₀ p q) := by
  have hq (n : ℕ) := gridOfSteps_size y p₀ hq₀ p q n (hseq n).1
  refine ⟨⟨p₀, hcop, rfl⟩, ?_, ?_, K, ?_⟩
  · simpa only [hq] using hlarge
  · apply Eventually.of_forall
    intro n
    rw [hq n]
    exact ⟨(hseq n).2.2.1, p n, (hseq n).2.1, rfl⟩
  · apply Eventually.of_forall
    intro n
    rw [hq n]
    exact (hseq n).2.2.2

/-- Start with an actual `Approached` witness. Retain the tested orders and
the very same denominators and steps, simultaneously for every anchor. -/
theorem approached_inputs {L : PrimePeriod.Edge} {μ : ℝ} {I : Set ℝ} {p₀ q₀ : ℕ}
    (hq₀ : 0 < q₀) (hcop : p₀.Coprime q₀)
    (h : Approached L μ I (step p₀ q₀)) :
    ∃ (p q m : ℕ → ℕ) (K : ℝ), Tendsto q atTop atTop ∧ Tendsto m atTop atTop ∧
      Tendsto (fun n => step (p n) (q n)) atTop (𝓝 (step p₀ q₀)) ∧
      (∀ n, 0 < q n ∧ (p n).Coprime (q n) ∧ step (p n) (q n) ∈ I ∧
        step p₀ q₀ < step (p n) (q n) ∧ (q n : ℝ) * (step (p n) (q n) - step p₀ q₀) ≤ K) ∧
      (∀ᶠ n in atTop, Through L μ (q n) (step (p n) (q n)) (m n)) ∧
      ∀ y, let G := gridOfSteps y p₀ hq₀ p q
           (∀ n, G.Q n + 1 = q n) ∧ ReducedSteps G ∧ Passage.Sampling G ∧ Passage.Primitive G := by
  obtain ⟨p, q, m, K, hq, hm, ht, hseq, htest⟩ := h
  refine ⟨p, q, m, K, hq, hm, ht, hseq, htest, fun y => ?_⟩
  have hs := reducedSteps_of_sequence (p := p) (K := K) hq₀ hcop hq
    (fun n => ⟨(hseq n).1, (hseq n).2.1, (hseq n).2.2.2⟩) y
  exact ⟨fun n => gridOfSteps_size y p₀ hq₀ p q n (hseq n).1, hs, passage_inputs hs⟩

end PrimePeriod.Primitive.Bridge
