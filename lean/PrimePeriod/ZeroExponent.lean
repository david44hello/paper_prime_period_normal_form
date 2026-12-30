-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import PrimePeriod.Main

/-!
# Why the exponent must be nonzero

At exponent zero the amplitude is constant along a cycle. The linear term
in the excess telescopes, so the zero displacement passes every test.
A chart would force a periodic function of phase to have nonzero constant
derivative at each sufficiently small nonzero amplitude.
-/

@[expose] public section
noncomputable section
open Set Filter Topology Finset

namespace PrimePeriod.ZeroExponent

def edge : Edge := fun _ d z _ ↦ -(d ^ 2 / ((2 : ℕ) : ℝ)) + z * d

theorem analytic (x : ℝ × ℝ × ℝ × ℝ) : AnalyticAt ℝ (edgeMap edge) x := by
  have hs : AnalyticAt ℝ (fun v : ℝ × ℝ × ℝ × ℝ ↦ v.2) x := analyticAt_snd
  have hd := analyticAt_fst.comp hs
  have hz := analyticAt_fst.comp (analyticAt_snd.comp hs)
  have hh : AnalyticAt ℝ (fun _ : ℝ × ℝ × ℝ × ℝ ↦ (2 : ℝ)⁻¹) x := analyticAt_const
  unfold edgeMap edge
  simp only [Nat.cast_ofNat, pow_two, div_eq_mul_inv]
  exact (((hd.mul hd).mul hh).neg).add (hz.mul hd)

theorem admissible (I : Set ℝ) : Admissible edge I := by
  intro t ht y
  have h := example_admissible 0 I t ht y
  have he : (fun d ↦ edge y d 0 t) = (fun d ↦ exampleEdge 0 y d 0 t) := by
    funext d
    simp [edge, exampleEdge, amp]
  refine ⟨analytic _, Eventually.of_forall fun _ ↦ rfl, ?_, ?_, ?_⟩
  · simp [edge]
  · rw [he]
    exact h.2.2.2.1
  · rw [he]
    exact h.2.2.2.2

theorem circleDomain (I : Set ℝ) : CircleDomain edge I := by
  intro t _
  exact ⟨Set.univ, univ_mem, 1, zero_lt_one, fun _ _ _ _ _ _ ↦
    ⟨fun _ ↦ rfl, fun _ ↦ analytic _⟩⟩

/-- The linear term sums to zero for any list with matching endpoints. -/
theorem closed_action {q : ℕ} (y t s : ℝ) (u : ℕ → ℝ) (hu : u q = u 0) :
    action edge 0 q y t s u = -∑ i ∈ range q, (u (i+1) - u i)^2 / 2 := by
  simp only [action, edge, Nat.cast_ofNat, amp, zero_mul, Real.exp_zero, mul_one]
  rw [sum_add_distrib, sum_neg_distrib, ← Finset.mul_sum, sum_range_sub,
    hu, sub_self, mul_zero, add_zero]

/-- All single-site variations at the zero list have zero first derivative. -/
theorem anchored (q : ℕ) (y t s : ℝ) : Anchored edge 0 q y t s (fun _ ↦ 0) := by
  refine ⟨rfl, rfl, ?_⟩
  intro j hj hjq
  let v := fun x : ℝ ↦ Function.update (fun _ : ℕ ↦ (0 : ℝ)) j x
  have hv (i : ℕ) : DifferentiableAt ℝ (fun x ↦ v x i) 0 := by
    by_cases h : i = j
    · subst i
      simp only [v, Function.update_self]
      exact differentiableAt_id
    · simp only [v, Function.update_of_ne h]
      exact differentiableAt_const _
  let d := fun i x ↦ v x (i+1) - v x i
  refine stationary_of_square_sum (q := q) (b := 0) (g := id)
    (f := fun x ↦ action edge 0 q y t s (v x))
    analyticAt_id (by simp) d (fun _ _ ↦ 1) ?_ ?_ ?_
  · intro i _
    exact ⟨(hv (i+1)).sub (hv i), by simp [d, v, Function.update_apply]⟩
  · exact fun _ _ ↦ differentiableAt_const _
  · refine Eventually.of_forall fun x ↦ ?_
    have he : v x q = v x 0 := by
      simp only [v, Function.update_of_ne hjq.ne', Function.update_of_ne hj.ne]
    simpa only [id_eq, mul_one] using closed_action y t s (v x) he

theorem zero_branch (q : ℕ) (y t r : ℝ) :
    Branch edge 0 q y t r (fun _ _ ↦ 0) :=
  ⟨fun _ ↦ rfl, fun _ _ _ ↦ analyticAt_const, fun s _ ↦ anchored q y t s⟩

theorem vanishes (q : ℕ) (y t r : ℝ) : Vanishes edge 0 q y t r :=
  ⟨fun _ _ ↦ 0, zero_branch q y t r, fun _ _ ↦ by simp [action, edge]⟩

theorem uniformVanishing (I : Set ℝ) : UniformVanishing edge 0 I := by
  intro J _ _
  exact ⟨1, zero_lt_one, fun t _ y _ q _ _ _ ↦ vanishes q y t 1⟩

/-- No restriction on the step, period or order is needed. -/
theorem through (q : ℕ) (t : ℝ) (n : ℕ) : Through edge 0 q t n := by
  intro y
  refine ⟨1, zero_lt_one, fun _ _ ↦ 0, zero_branch q y t 1, ?_⟩
  intro j _
  simp [action, edge]

theorem primeTests (I : Set ℝ) {S : Set ℕ} {N : ℕ → ℕ}
    (hS : ∀ m, ∃ q ∈ S, q.Prime ∧ m ≤ q)
    (hN : ∀ n, ∀ᶠ q in atTop, q ∈ S → q.Prime → n ≤ N q) :
    PrimeTests edge 0 I S N :=
  ⟨hS, hN, Eventually.of_forall fun q _ _ p _ _ ↦ through q (step p q) (N q)⟩

section Obstruction

variable {U : Set ℝ} {R t z : ℝ} (C : Chart edge 0 U R)

/-- On a closed orbit the diagonal chart identity makes the action zero.
The sum of squares then forces the first increment to vanish at every phase. -/
private theorem diagonal {p q : ℕ} (hq : 0 < q) (ht : t ∈ U)
    (hclose : (q : ℝ) * t = p * (2 * Real.pi)) (hz : |z| < R) (y : ℝ) :
    C.a (y+t) z t = C.a y z t := by
  let u := chain C.a 0 y t z (fun _ ↦ 0)
  have hu (i : ℕ) : u i = C.a (phase y t i) z t := by
    simp [u, chain, change, amp]
  have hends : u q = u 0 := by
    simp only [hu, phase, hclose, Nat.cast_zero, zero_mul, add_zero]
    exact (C.periodic t ht z).1.nat_mul p y
  have hact : action edge 0 q y t z u = 0 := by
    simpa [u] using
      chart_telescope C ht hclose y z (fun _ ↦ 0) rfl
        (fun _ _ ↦ ⟨by simpa using C.pos, by simpa [amp] using hz⟩)
  rw [closed_action y t z u hends, neg_eq_zero] at hact
  have hfirst := (Finset.sum_eq_zero_iff_of_nonneg
    (fun i _ ↦ div_nonneg (sq_nonneg (u (i+1) - u i)) (by norm_num : (0:ℝ) ≤ 2))).mp
      hact 0 (mem_range.mpr hq)
  have hsq : (u (0+1) - u 0) ^ 2 = 0 := by linarith
  simpa [hu, phase, sub_eq_zero] using sq_eq_zero_iff.mp hsq

private theorem square_deriv {f : ℝ → ℝ} {x : ℝ}
    (hf : DifferentiableAt ℝ f x) (hz : f x = 0) :
    HasDerivAt (fun u ↦ f u ^ 2 / 2) 0 x := by
  simpa [pow_two, hz] using (hf.hasDerivAt.mul hf.hasDerivAt).div_const (2 : ℝ)

/-- Set u = y+t+d and x = y+t. After moving the linear terms to the left,
both square terms on the right have zero derivative at u = x. -/
private theorem phase_deriv (ht : t ∈ U) (hz : |z| < R)
    (ha : ∀ y, C.a (y+t) z t = C.a y z t) (x : ℝ) :
    HasDerivAt (fun u ↦ C.W u z t - z * C.a u z t - z * u) 0 x := by
  let y := x - t
  have hy : y + t = x := sub_add_cancel x t
  have hax : C.a x z t = C.a y z t := by simpa only [hy] using ha y
  let d := fun u : ℝ ↦ u - x
  let e := fun u ↦ d u + C.a u z t - C.a y z t
  let k := fun u ↦ C.K y (d u) z t
  have hd : DifferentiableAt ℝ d x := by unfold d; fun_prop
  have hdx : d x = 0 := sub_self x
  have hA : DifferentiableAt ℝ (fun u ↦ C.a u z t) x := by
    have hg : DifferentiableAt ℝ (fun u : ℝ ↦ (u,z,t)) x := by fun_prop
    exact (C.regular t ht x z hz).1.differentiableAt.comp x hg
  have he : DifferentiableAt ℝ e x := (hd.add hA).sub (differentiableAt_const _)
  have hk : DifferentiableAt ℝ k x := by
    let g := fun u ↦ (y, d u, z, t)
    have hg : DifferentiableAt ℝ g x := by unfold g; fun_prop
    have hK : DifferentiableAt ℝ (edgeMap C.K) (g x) := by
      simp only [g, hdx]
      exact (C.weight t ht y 0 z (by simpa using C.pos) hz).1.differentiableAt
    exact hK.comp x hg
  have hquad : HasDerivAt (fun u ↦ d u ^ 2 / 2 * k u) 0 x := by
    have h := (square_deriv hd hdx).mul hk.hasDerivAt
    simp [hdx] at h
    exact h
  let c := C.W y z t - z * C.a y z t - z * x
  have hright := ((hasDerivAt_const x c).sub
    (square_deriv he (by simp [e, hdx, hax]))).add hquad
  rw [sub_zero, add_zero] at hright
  apply hright.congr_of_eventuallyEq
  have hsmall : ∀ᶠ u in 𝓝 x, |d u| < R :=
    hd.continuousAt.abs.eventually (gt_mem_nhds (by simpa [hdx] using C.pos))
  filter_upwards [hsmall] with u hu
  have h := C.identity t ht y (d u) z hu hz
  have hu' : y + t + d u = u := by rw [hy]; unfold d; ring
  simp only [transformed, edge, Nat.cast_ofNat, amp, zero_mul, Real.exp_zero, mul_one, hu'] at h
  dsimp only [Pi.add_apply, Pi.sub_apply, c, e, k, d] at h ⊢
  linarith only [h]

include C in
/-- A chart cannot contain even one step with a closed orbit. -/
theorem no_chart {p q : ℕ} (hq : 0 < q) (ht : t ∈ U)
    (hclose : (q : ℝ) * t = p * (2 * Real.pi)) : False := by
  obtain ⟨z, hz, hzR⟩ := exists_between C.pos
  have hsmall : |z| < R := by rwa [abs_of_pos hz]
  have hd := phase_deriv C ht hsmall (diagonal C hq ht hclose hsmall)
  have heq := is_const_of_deriv_eq_zero (fun x ↦ (hd x).differentiableAt)
    (fun x ↦ (hd x).deriv) (0 + 2 * Real.pi) 0
  have hW : C.W (0 + 2 * Real.pi) z t = C.W 0 z t := (C.periodic t ht z).2 0
  have ha : C.a (0 + 2 * Real.pi) z t = C.a 0 z t := (C.periodic t ht z).1 0
  rw [hW, ha] at heq
  linarith only [heq, mul_pos hz Real.pi_pos]

end Obstruction

/-- Every nonempty open set of allowed steps contains a rational step. -/
theorem not_normalForm {I : Set ℝ} (hne : I.Nonempty) (ho : IsOpen I)
    (hi : I ⊆ Ioo 0 Real.pi) : ¬ NormalForm edge 0 I := by
  intro hn
  obtain ⟨t, ht⟩ := hne
  have hall : ∀ m : ℕ, ∃ q ∈ (Set.univ : Set ℕ), q.Prime ∧ m ≤ q := by
    intro m
    obtain ⟨q, hmq, hq⟩ := Nat.exists_infinite_primes m
    exact ⟨q, Set.mem_univ _, hq, hmq⟩
  obtain ⟨p,q,_,_,hs⟩ := prime_approach ho hi ht hall
  obtain ⟨_,hq,_,hs0,_⟩ := hs 0
  obtain ⟨U,hU,R,⟨C⟩⟩ := hn _ hs0
  apply no_chart C (p := p 0) hq.pos (mem_of_mem_nhds hU)
  have hq' : (q 0 : ℝ) ≠ 0 := by exact_mod_cast hq.ne_zero
  rw [step, Nat.cast_ofNat, mul_comm (q 0 : ℝ), div_mul_cancel₀ _ hq', mul_comm]

/-- The analytic periodic edge satisfies all tests at exponent zero but has
no normal form on any nonempty open set of allowed steps. -/
theorem counterexample {I : Set ℝ} (hne : I.Nonempty) (ho : IsOpen I)
    (hi : I ⊆ Ioo 0 Real.pi) :
    Admissible edge I ∧ CircleDomain edge I ∧
      (∀ q t n, Through edge 0 q t n) ∧ UniformVanishing edge 0 I ∧
      ¬ NormalForm edge 0 I :=
  ⟨admissible I, circleDomain I, through, uniformVanishing I, not_normalForm hne ho hi⟩


end PrimePeriod.ZeroExponent

end
