-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import PrimePeriod.JetChanges
public import PrimePeriod.JetSubstitution

@[expose] public section

/-!
# Recentring at zero

In addition to the common moving anchor, one may ask for the original
anchored tests on the residual. Solve the original problem at the shifted
phase and amplitude, adding the displacement `a y s t` at every site.
The pullback then has anchor exactly zero. The joint critical value has
vanishing jets along the shifted parameter curve by analytic division.
-/

noncomputable section
namespace PrimePeriod.JetChanges
open Filter Topology Finset Set AnchorJets
open Passage (tcoef)

variable {L : Edge} {a W : Vertex} {μ y t : ℝ} {p q n : ℕ} {I : Set ℝ}

/-- Uniform vanishing of the vertical jets in a phase germ implies
vanishing along any analytic curve through the same base point. -/
theorem jet_on_curve {F : Param → ℝ} {g : ℝ → Param}
    (hF : AnalyticAt ℝ F (y,0)) (hg : AnalyticAt ℝ g 0) (h0 : g 0 = (y,0))
    (hz : ∀ᶠ x in 𝓝 y, ∀ j ≤ n, iteratedDeriv j (fun r => F (x,r)) 0 = 0) :
    ∀ j ≤ n, iteratedDeriv j (fun s => F (g s)) 0 = 0 := by
  induction n generalizing F with
  | zero =>
    intro j hj
    have h := hz.self_of_nhds 0 le_rfl
    simpa [Nat.eq_zero_of_le_zero hj,h0] using h
  | succ n ih =>
    let f : Param → ℝ := fun z => F (z.2,z.1)
    have hf : AnalyticAt ℝ f (0,y) :=
      hF.comp_of_eq (f := fun z : Param => (z.2,z.1)) (analyticAt_snd.prod analyticAt_fst) rfl
    have hzero : ∀ᶠ x in 𝓝 y, f (0,x) = 0 := by
      filter_upwards [hz] with x hx
      simpa [f] using hx 0 (Nat.zero_le _)
    obtain ⟨k,hk,he⟩ := analyticAt_div_fst hf hzero
    let H : Param → ℝ := fun z => k (z.2,z.1)
    have hH : AnalyticAt ℝ H (y,0) :=
      hk.comp_of_eq (f := fun z : Param => (z.2,z.1)) (analyticAt_snd.prod analyticAt_fst) rfl
    have hs : Tendsto (fun z : Param => (z.2,z.1)) (𝓝 (y,0)) (𝓝 (0,y)) :=
      continuous_snd.continuousAt.tendsto.prodMk_nhds continuous_fst.continuousAt.tendsto
    have heq : ∀ᶠ z : Param in 𝓝 (y,0), F z = z.2 * H z := hs.eventually he
    have hlower : ∀ᶠ x in 𝓝 y, ∀ j ≤ n, iteratedDeriv j (fun r => H (x,r)) 0 = 0 := by
      filter_upwards [hz, horizontal hH.eventually_analyticAt,
        horizontal (eventually_eventually_nhds.mpr heq)] with x hx ha hb
      intro j hj
      have h : (fun r => F (x,r)) =ᶠ[𝓝 0] fun r => r * H (x,r) + 0 :=
        (vertical hb).mono fun r hr => by simpa using hr
      have hh : tcoef (fun r => H (x,r)) j = 0 := by
        rw [← JetScaled.coef_shift ha.curry_right 0, ← Passage.Taylor.tcoef_congr h,
          tcoef, hx (j+1) (Nat.succ_le_succ hj), zero_div]
      exact (div_eq_zero_iff.mp hh).resolve_right (by positivity)
    have hind := ih hH hlower
    have eq : (fun s => F (g s)) =ᶠ[𝓝 0] fun s => (g s).2 * H (g s) := by
      have ht := hg.continuousAt.tendsto
      rw [h0] at ht
      exact ht.eventually heq
    have h1 : AnalyticAt ℝ (fun s => (g s).2) 0 := analyticAt_snd.comp hg
    have h2 : AnalyticAt ℝ (fun s => H (g s)) 0 := hH.comp_of_eq hg h0
    intro j hj
    rw [eq.iteratedDeriv_eq, iteratedDeriv_fun_mul h1.contDiffAt h2.contDiffAt]
    apply sum_eq_zero
    intro i _
    by_cases hi : i = 0
    · simp [hi,h0]
    · rw [hind (j-i) (by omega), mul_zero]

/-- Each of finitely many different site germs is analytic on a common
interval. Periodicity extends this statement to all the natural indices. -/
theorem Row.branch {v : ℝ → ℕ → ℝ} (hv : Row q (fun _ => 0) v) (hq : 0 < q)
    (ha : ∀ᶠ s in 𝓝 (0 : ℝ), Anchored L μ q y t s (v s)) :
    ∃ r > 0, Branch L μ q y t r v := by
  have hf : ∀ᶠ s in 𝓝 (0 : ℝ), ∀ i ∈ range q, AnalyticAt ℝ (fun b => v b i) s :=
    (range q).eventually_all.mpr fun i _ => (hv.analytic i).eventually_analyticAt
  obtain ⟨r,hr,he⟩ := Metric.eventually_nhds_iff.mp (hf.and ha)
  refine ⟨r,hr,hv.zero,?_,?_⟩
  · intro i s hs
    have hmod : (fun b => v b i) = (fun b => v b (i % q)) := by
      funext b
      have h := (hv.periodic b).nat_mul (i / q) (i % q)
      simpa [mul_comm (i / q) q, Nat.mod_add_div] using h
    rw [hmod]
    exact (he (y := s) (by simpa [Real.dist_eq, abs_lt] using hs)).1 _
      (mem_range.mpr (Nat.mod_lt _ hq))
  · intro s hs
    exact (he (y := s) (by simpa [Real.dist_eq] using hs)).2

theorem inverse_at_anchor (a : Vertex) (μ y t s : ℝ) :
    inverse a μ y t s (a y s t) = 0 := by
  apply nearestRoot_eq
  · simp [change, amp]
  · intro v _ hv
    simpa using hv

def recurve (a : Vertex) (μ y t s : ℝ) : Param := shiftCurve μ y s (a y s t)

theorem RegularAt.recurve (ha : RegularAt a t) (μ y : ℝ) :
    AnalyticAt ℝ (JetChanges.recurve a μ y t) 0 ∧ JetChanges.recurve a μ y t 0 = (y,0) := by
  have h : AnalyticAt ℝ (fun s => a y s t) 0 :=
    (ha.analytic y).comp_of_eq (f := fun s => (y,s,t))
      (analyticAt_const.prod (analyticAt_id.prod analyticAt_const)) rfl
  exact ⟨(analyticAt_const.add h).prod (analyticAt_id.mul (analyticAt_const.mul h).rexp),
    by simp [JetChanges.recurve, ha.zero]⟩

def shiftedRow (a : Vertex) (μ y t : ℝ) (u : Param → AnchorJets.W q)
    (s : ℝ) (i : ℕ) := path (u (recurve a μ y t s)) (i % q) + a y s t

variable {u : Param → AnchorJets.W q}

theorem shifted_row (hu : Joint L μ q t y u) (ha : RegularAt a t) :
    Row q (fun s => a y s t) (shiftedRow a μ y t u) := by
  obtain ⟨hg,h0⟩ := ha.recurve μ y
  constructor
  · intro i
    simp [shiftedRow, h0, hu.zero, ha.zero]
  · intro i
    have h : AnalyticAt ℝ (fun s => a y s t) 0 :=
      (ha.analytic y).comp_of_eq (f := fun s => (y,s,t))
        (analyticAt_const.prod (analyticAt_id.prod analyticAt_const)) rfl
    exact (path_an (hu.an.comp_of_eq hg h0) (i%q)).add h
  · intro s i
    simp [shiftedRow, Nat.add_mod_right]
  · intro s
    simp [shiftedRow]

theorem shiftedRow_eq (a : Vertex) (μ y t : ℝ) (u : Param → AnchorJets.W q) (s : ℝ)
    (i : ℕ) (hi : i ≤ q) :
    shiftedRow a μ y t u s i = path (u (recurve a μ y t s)) i + a y s t := by
  rcases hi.eq_or_lt with h | h
  · simp [shiftedRow, h]
  · rw [shiftedRow, Nat.mod_eq_of_lt h]

theorem shifted_value (L : Edge) (a : Vertex) (μ y t : ℝ) (u : Param → AnchorJets.W q)
    (s : ℝ) :
    action L μ q y t s (shiftedRow a μ y t u s) =
      value L μ q t u (recurve a μ y t s) := by
  change _ = action L μ q (y + a y s t) t (amp μ s (a y s t))
    (path (u (recurve a μ y t s)))
  rw [shift_action]
  exact action_congr (shiftedRow_eq _ _ _ _ _ _)

theorem shifted_stationary {s : ℝ} (a : Vertex) (μ y t : ℝ) (u : Param → AnchorJets.W q)
    (h : Anchored L μ q (y + a y s t) t (amp μ s (a y s t)) (path (u (recurve a μ y t s))))
    (i : ℕ) (hi : 0 < i) (hiq : i < q) :
    HasDerivAt (fun w => action L μ q y t s (vary q (shiftedRow a μ y t u s) i w)) 0
      (shiftedRow a μ y t u s i) := by
  let c := a y s t
  let f := fun w => action L μ q (y+c) t (amp μ s c)
    (Function.update (path (u (recurve a μ y t s))) i w)
  have he : (fun w => action L μ q y t s (vary q (shiftedRow a μ y t u s) i w)) =
      fun w => f (w-c) := by
    funext w
    rw [show f (w-c) = _ from shift_action L μ q y t s c
      (Function.update (path (u (recurve a μ y t s))) i (w-c))]
    apply action_congr
    intro j hj
    simp only [vary, ite_eq_right hi.ne']
    by_cases hj' : j = i
    · simp [hj']
    · rw [Function.update_of_ne hj', Function.update_of_ne hj', shiftedRow_eq _ _ _ _ _ _ j hj]
  rw [he]
  apply HasDerivAt.comp_sub_const _ c (f := f)
  rw [shiftedRow_eq _ _ _ _ _ _ i hiq.le, add_sub_cancel_right]
  exact h.2.2 _ hi hiq

/-- Exact interior stationarity is retained after recentering. -/
theorem recentered_branch (hu : Joint L μ q t y u) (hL : Admissible L I) (ht : t ∈ I)
    (hq : 0 < q) (hc : (q : ℝ) * t = p * (2 * Real.pi))
    (ha : RegularAt a t) (hW : RegularAt W t) :
    ∃ r > 0, Branch (residual L a W μ) μ q y t r
      (pullRow a μ y t (shiftedRow a μ y t u)) := by
  let v := pullRow a μ y t (shiftedRow a μ y t u)
  have hw := shifted_row hu ha
  have hv : Row q (fun _ => 0) v := by
    simpa only [inverse_at_anchor] using hw.pull hc ha μ y
  have hd : ∀ᶠ s in 𝓝 (0 : ℝ), ∀ i ∈ range q,
      DifferentiableAt ℝ (change a μ (phase y t i) t s) (v s i) :=
    (range q).eventually_all.mpr fun i _ => (hv.factor_regular ha μ y i).2
  obtain ⟨hg,h0⟩ := ha.recurve μ y
  have hlim := hg.continuousAt.tendsto
  rw [h0] at hlim
  apply hv.branch hq
  filter_upwards [hlim.eventually (hu.regular hL ht), hd, hw.link ha μ y] with s hs hd' hl
  refine ⟨hv.anchor s, (hv.closed s).trans (hv.anchor s), ?_⟩
  intro i hi hiq
  have hstat := shifted_stationary (L := L) (s := s) a μ y t u
    (anchored_of_gradient hs.2.1 hs.2.2) i hi hiq
  have hnew := residual_hasDerivAt hc ha hW (hv.closed s) hl hiq (hd' i (mem_range.mpr hiq)) hstat
  rw [zero_mul] at hnew
  simpa only [vary, ite_eq_right hi.ne'] using hnew

theorem through_residual (hL : Admissible L I) (ht : t ∈ I) (h : Through L μ q t n)
    (hq : 0 < q) (hc : (q : ℝ) * t = p * (2 * Real.pi))
    (ha : RegularAt a t) (hW : RegularAt W t) : Through (residual L a W μ) μ q t n := by
  intro y
  obtain ⟨u,hu⟩ := exists_joint hL ht μ y q
  obtain ⟨r,hr,hb⟩ := recentered_branch hu hL ht hq hc ha hW
  refine ⟨r,hr,_,hb,fun j hj => ?_⟩
  have hv := pull_value (shifted_row hu ha) hc ha hW L μ y
  have he := value_an hu.an (hu.regular hL ht).self_of_nhds.2.1
  obtain ⟨hg,h0⟩ := ha.recurve μ y
  rw [hv.iteratedDeriv_eq]
  simp_rw [shifted_value]
  exact jet_on_curve he hg h0 (hu.value_test hL ht h) j hj

end PrimePeriod.JetChanges
