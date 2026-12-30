-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import PrimePeriod.JetCyclic

@[expose] public section

/-!
# Transport of stationary jets

A row is periodic on the entire natural-number index set. Its anchor
is prescribed for every amplitude, though only the germ at zero is tested.
The old and new configurations agree under the site changes near zero,
on a single neighborhood for all the sites of the period.
-/

noncomputable section
namespace PrimePeriod.JetChanges
open Filter Topology Finset AnchorJets

variable {a W : Vertex} {L : Edge} {μ y t : ℝ} {p q n i : ℕ}
    {u v : ℝ → ℕ → ℝ} {c : ℝ → ℝ}

/-- Analytic periodic configurations through the zero row. -/
structure Row (q : ℕ) (c : ℝ → ℝ) (u : ℝ → ℕ → ℝ) : Prop where
  zero : ∀ i, u 0 i = 0
  analytic : ∀ i, AnalyticAt ℝ (fun s => u s i) 0
  periodic : ∀ s, Function.Periodic (u s) q
  anchor : ∀ s, u s 0 = c s

theorem Row.closed (h : Row q c u) (s : ℝ) : u s q = u s 0 := by
  simpa using h.periodic s 0

def pullRow (a : Vertex) (μ y t : ℝ) (u : ℝ → ℕ → ℝ) (s : ℝ) (i : ℕ) :=
  inverse a μ (phase y t i) t s (u s i)

theorem Row.pull (h : Row q c u) (hc : (q : ℝ) * t = p * (2 * Real.pi))
    (ha : RegularAt a t) (μ y : ℝ) :
    Row q (fun s => inverse a μ y t s (c s)) (pullRow a μ y t u) := by
  constructor
  · intro i
    simp [pullRow, h.zero, ha.inverse_zero]
  · intro i
    exact (ha.inverse_curve μ _ (h.analytic i) (h.zero i)).1
  · intro s i
    have he : phase y t (i+q) = phase y t i + p * (2 * Real.pi) := by
      simp [phase, add_mul, hc, add_assoc]
    dsimp only [pullRow]
    rw [he, h.periodic s i]
    exact (ha.inverse_periodic μ s _).nat_mul p _
  · intro s
    simp [pullRow, phase, h.anchor]

theorem Row.link (h : Row q c u) (ha : RegularAt a t) (μ y : ℝ) :
    ∀ᶠ s in 𝓝 (0 : ℝ), ∀ i ≤ q, chain a μ y t s (pullRow a μ y t u s) i = u s i := by
  have hlink : ∀ᶠ s in 𝓝 (0 : ℝ), ∀ i ∈ range (q+1),
      chain a μ y t s (pullRow a μ y t u s) i = u s i := by
    apply (range (q+1)).eventually_all.mpr
    intro i _
    exact (ha.inverse_curve μ _ (h.analytic i) (h.zero i)).2
  simpa only [mem_range, Nat.lt_succ_iff] using hlink

def factor (a : Vertex) (μ y t : ℝ) (v : ℝ → ℕ → ℝ) (i : ℕ) (s : ℝ) :=
  deriv (change a μ (phase y t i) t s) (v s i)

/-- The scalar Jacobian entry is analytic in amplitude. The derivative
in its definition is genuine for every sufficiently small amplitude. -/
theorem Row.factor_regular (h : Row q c v) (ha : RegularAt a t) (μ y : ℝ) (i : ℕ) :
    AnalyticAt ℝ (factor a μ y t v i) 0 ∧ ∀ᶠ s in 𝓝 (0 : ℝ),
      DifferentiableAt ℝ (change a μ (phase y t i) t s) (v s i) := by
  let f := fun x : Param => change a μ (phase y t i) t x.1 x.2
  let g := fun s => (s, v s i)
  have hg : AnalyticAt ℝ g 0 := analyticAt_id.prod (h.analytic i)
  have hf : AnalyticAt ℝ f (g 0) :=
    RegularAt.change_an (Y := fun _ => phase y t i) (T := fun _ => t)
      (S := Prod.fst) (U := Prod.snd) ha μ analyticAt_const analyticAt_const
      analyticAt_fst analyticAt_snd rfl
  have he : ∀ᶠ s in 𝓝 (0 : ℝ), AnalyticAt ℝ f (g s) :=
    hg.continuousAt.eventually hf.eventually_analyticAt
  refine ⟨?_, he.mono fun _ hs => hs.curry_right.differentiableAt⟩
  apply ((eval_analytic hf.fderiv ed).comp hg).congr
  filter_upwards [he] with s hs
  exact (d_deriv hs.differentiableAt).symm

theorem mul_jet {f g : ℝ → ℝ} (hf : AnalyticAt ℝ f 0) (hg : AnalyticAt ℝ g 0)
    (hz : ∀ j ≤ n, iteratedDeriv j f 0 = 0) (j : ℕ) (hj : j ≤ n) :
    iteratedDeriv j (fun s => f s * g s) 0 = 0 := by
  rw [iteratedDeriv_fun_mul hf.contDiffAt hg.contDiffAt]
  apply sum_eq_zero
  intro k hk
  rw [hz k ((Nat.lt_succ_iff.mp (mem_range.mp hk)).trans hj)]
  simp

theorem pull_value (h : Row q c u) (hc : (q : ℝ) * t = p * (2 * Real.pi))
    (ha : RegularAt a t) (hW : RegularAt W t) (L : Edge) (μ y : ℝ) :
    (fun s => action (residual L a W μ) μ q y t s (pullRow a μ y t u s)) =ᶠ[𝓝 0]
      fun s => action L μ q y t s (u s) := by
  filter_upwards [h.link ha μ y] with s hs
  rw [action_residual hc hW.periodic L a μ y s ((h.pull hc ha μ y).closed s)]
  exact action_congr hs

theorem pull_deriv (h : Row q c u) (hc : (q : ℝ) * t = p * (2 * Real.pi))
    (ha : RegularAt a t) (hW : RegularAt W t) (hs : StationaryJets L μ q y t u n)
    (hi : i < q) :
    ∀ᶠ s in 𝓝 (0 : ℝ), HasDerivAt
      (fun w => action (residual L a W μ) μ q y t s (vary q (pullRow a μ y t u s) i w))
      (partialAt L μ q y t s (u s) i * factor a μ y t (pullRow a μ y t u) i s)
      (pullRow a μ y t u s i) := by
  have hv := h.pull hc ha μ y
  filter_upwards [h.link ha μ y, (hv.factor_regular ha μ y i).2, hs.genuine] with s hl hd hg
  exact residual_hasDerivAt hc ha hW (hv.closed s) hl hi hd (hg i hi)

theorem pull_partial (h : Row q c u) (hc : (q : ℝ) * t = p * (2 * Real.pi))
    (ha : RegularAt a t) (hW : RegularAt W t) (hs : StationaryJets L μ q y t u n)
    (hi : i < q) :
    (fun s => partialAt (residual L a W μ) μ q y t s (pullRow a μ y t u s) i) =ᶠ[𝓝 0]
      fun s => partialAt L μ q y t s (u s) i * factor a μ y t (pullRow a μ y t u) i s :=
  (pull_deriv h hc ha hW hs hi).mono fun _ hd => hd.deriv

/-- Both the value and all cyclic stationarity equations are transported
through exactly the requested order. No condition on the old edge is needed. -/
theorem pull_jets (h : Row q c u) (hc : (q : ℝ) * t = p * (2 * Real.pi))
    (ha : RegularAt a t) (hW : RegularAt W t) (hs : StationaryJets L μ q y t u n) :
    StationaryJets (residual L a W μ) μ q y t (pullRow a μ y t u) n := by
  have hv := pull_value h hc ha hW L μ y
  have he := h.pull hc ha μ y
  constructor
  · exact hs.value_analytic.congr hv.symm
  · intro i hi
    exact ((hs.partial_analytic i hi).mul (he.factor_regular ha μ y i).1).congr
      (pull_partial h hc ha hW hs hi).symm
  · simp only [← mem_range (n := q)]
    apply (range q).eventually_all.mpr
    intro i hi
    exact (pull_deriv h hc ha hW hs (mem_range.mp hi)).mono
      fun _ hd => hd.differentiableAt.hasDerivAt
  · intro j hj
    exact (hv.iteratedDeriv_eq j).trans (hs.value_zero j hj)
  · intro i hi j hj
    rw [(pull_partial h hc ha hW hs hi).iteratedDeriv_eq j]
    exact mul_jet (hs.partial_analytic i hi) (he.factor_regular ha μ y i).1
      (hs.partial_zero i hi) j hj

end PrimePeriod.JetChanges
