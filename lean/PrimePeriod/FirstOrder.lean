-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import PrimePeriod.Main
public import PrimePeriod.AnchorJets

/-!
# First-order tests for the third Fourier mode

The displacement and its increment vanish at zero amplitude. Thus only the
explicit amplitude factor contributes to the first derivative, for *every*
analytic anchored branch. A geometric sum then detects precisely the steps
at which the third mode is resonant.
-/

@[expose] public section
noncomputable section
open Set Filter Topology
namespace PrimePeriod.FirstOrder

def edge : Edge := fun y d z _ ↦ -(d ^ 2 / ((2 : ℕ) : ℝ)) + z * Real.cos (3 * y)

theorem analytic (x : ℝ × ℝ × ℝ × ℝ) : AnalyticAt ℝ (edgeMap edge) x := by
  have hy : AnalyticAt ℝ (fun v : ℝ × ℝ × ℝ × ℝ ↦ v.1) x := by apply analyticAt_fst
  have hs : AnalyticAt ℝ (fun v : ℝ × ℝ × ℝ × ℝ ↦ v.2) x := by apply analyticAt_snd
  have hd : AnalyticAt ℝ (fun v : ℝ × ℝ × ℝ × ℝ ↦ v.2.1) x :=
    (analyticAt_fst (𝕜 := ℝ) (p := x.2)).comp hs
  have ht : AnalyticAt ℝ (fun v : ℝ × ℝ × ℝ × ℝ ↦ v.2.2) x :=
    (analyticAt_snd (𝕜 := ℝ) (p := x.2)).comp hs
  have hz : AnalyticAt ℝ (fun v : ℝ × ℝ × ℝ × ℝ ↦ v.2.2.1) x :=
    analyticAt_fst.comp ht
  have h3 : AnalyticAt ℝ (fun _ ↦ (3 : ℝ)) x := analyticAt_const
  have h2 : AnalyticAt ℝ (fun _ ↦ (2 : ℝ)⁻¹) x := analyticAt_const
  unfold edgeMap edge
  simp only [Nat.cast_ofNat, pow_two, div_eq_mul_inv]
  exact ((hd.mul hd).mul h2).neg.add (hz.mul (Real.analyticAt_cos.comp (h3.mul hy)))

theorem periodic (d z t : ℝ) : Function.Periodic (fun y ↦ edge y d z t) (2 * Real.pi) := by
  intro y
  have h := Real.cos_add_nat_mul_two_pi (3 * y) 3
  norm_num only [Nat.cast_ofNat] at h
  simp only [edge, mul_add, h]

theorem admissible (I : Set ℝ) : Admissible edge I := by
  intro t ht y
  have he : (fun d ↦ edge y d 0 t) = fun d ↦ exampleEdge 0 y d 0 t := by
    funext d
    simp [edge, exampleEdge, amp]
  obtain ⟨_, _, _, h₁, h₂⟩ := example_admissible 0 I t ht y
  exact ⟨analytic _, Eventually.of_forall fun v ↦ periodic v.1 v.2 t y,
    by simp [edge], by rw [he, h₁], by rw [he]; exact h₂⟩

theorem data_of_interval {μ : ℝ} {I : Set ℝ} (hμ : μ ≠ 0) (hc : OrdConnected I)
    (hne : I.Nonempty) (ho : IsOpen I) (hi : I ⊆ Ioo 0 Real.pi) : Data edge μ I := by
  refine ⟨hμ, hc, hne, ho, hi, admissible I, ?_⟩
  exact fun _ _ ↦ ⟨univ, univ_mem, 1, zero_lt_one, fun t _ d z _ _ ↦
    ⟨periodic d z t, fun _ ↦ analytic _⟩⟩

theorem exists_branch (μ y t : ℝ) (q : ℕ) :
    ∃ r > 0, ∃ u, Branch edge μ q y t r u := by
  obtain ⟨v, hv⟩ := AnchorJets.exists_joint (admissible univ) (mem_univ t) μ y q
  obtain ⟨r, hr, hb⟩ := hv.branch (admissible univ) (mem_univ t)
  exact ⟨r, hr, _, hb⟩

variable {μ y t r : ℝ} {p q : ℕ} {u : ℝ → ℕ → ℝ}

theorem first_derivative (hr : 0 < r) (hu : Branch edge μ q y t r u) :
    HasDerivAt (fun s ↦ action edge μ q y t s (u s))
      (∑ i ∈ Finset.range q, Real.cos (3 * phase y t i)) 0 := by
  have du (i : ℕ) := (hu.2.1 i 0 ⟨neg_lt_zero.mpr hr, hr⟩).differentiableAt.hasDerivAt
  refine HasDerivAt.fun_sum (u := Finset.range q)
    (A := fun i s ↦ edge (phase y t i + u s i) (u s (i+1) - u s i) (amp μ s (u s i)) t)
    (A' := fun i ↦ Real.cos (3 * phase y t i)) ?_
  intro i _
  have hd := (du (i+1)).sub (du i)
  have hz := (hasDerivAt_id' (0 : ℝ)).mul ((du i).const_mul μ).exp
  have hc := (((du i).const_add (phase y t i)).const_mul 3).cos
  simpa [edge, amp, pow_two, hu.1] using! ((hd.mul hd).div_const 2).neg.add (hz.mul hc)

/-- A test through order one is equivalent to vanishing of the phase sum.
The reverse implication includes existence of a critical branch at every phase. -/
theorem through_one_iff_sum :
    Through edge μ q t 1 ↔ ∀ y : ℝ, (∑ i ∈ Finset.range q, Real.cos (3 * phase y t i)) = 0 := by
  constructor
  · intro h y
    obtain ⟨r, hr, u, hu, hj⟩ := h y
    simpa only [iteratedDeriv_one, (first_derivative hr hu).deriv] using hj 1 le_rfl
  · intro h y
    obtain ⟨r, hr, u, hu⟩ := exists_branch μ y t q
    refine ⟨r, hr, u, hu, ?_⟩
    intro j hj
    interval_cases j
    · simp [action, edge, amp, hu.1]
    · rw [iteratedDeriv_one, (first_derivative hr hu).deriv, h y]

/-- Write the complex phase sum as a geometric series with ratio the
`(3*p)`-th power of a primitive `q`-th root. -/
private theorem phase_sum_complex (p q : ℕ) (y : ℝ) :
    (∑ i ∈ Finset.range q, Real.cos (3 * phase y (step p q) i)) =
      (Complex.exp (↑(3 * y) * Complex.I) *
        ∑ i ∈ Finset.range q, (Complex.exp (2 * Real.pi * Complex.I / q) ^ (3 * p)) ^ i).re := by
  rw [Finset.mul_sum, Complex.re_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [← Complex.exp_natCast_mul, ← Complex.exp_natCast_mul, ← Complex.exp_add,
    ← Complex.exp_ofReal_mul_I_re]
  congr 2
  unfold phase step
  push_cast
  ring

theorem phase_sum (p : ℕ) (hq : 0 < q) (y : ℝ) :
    (∑ i ∈ Finset.range q, Real.cos (3 * phase y (step p q) i)) =
      if q ∣ 3 * p then (q : ℝ) * Real.cos (3 * y) else 0 := by
  rw [phase_sum_complex]
  let ζ := Complex.exp (2 * Real.pi * Complex.I / q)
  have hζ : IsPrimitiveRoot ζ q := Complex.isPrimitiveRoot_exp q hq.ne'
  split_ifs with hd
  · rw [(hζ.pow_eq_one_iff_dvd _).mpr hd]
    simp only [one_pow, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one,
      Complex.mul_re, Complex.natCast_re, Complex.natCast_im, mul_zero, sub_zero,
      Complex.exp_ofReal_mul_I_re]
    ring
  · have hpow : (ζ ^ (3 * p)) ^ q = 1 := by
      rw [← pow_mul, mul_comm, pow_mul, hζ.pow_eq_one, one_pow]
    rw [geom_sum_eq (mt (hζ.pow_eq_one_iff_dvd _).mp hd), hpow]
    simp

/-- The exact first derivative, including unreduced rational steps. -/
theorem first_derivative_step (hq : 0 < q) (hr : 0 < r)
    (hu : Branch edge μ q y (step p q) r u) :
    HasDerivAt (fun s ↦ action edge μ q y (step p q) s (u s))
      (if q ∣ 3 * p then (q : ℝ) * Real.cos (3 * y) else 0) 0 := by
  rw [← phase_sum p hq y]
  exact first_derivative hr hu

theorem through_one_iff (hq : 0 < q) : Through edge μ q (step p q) 1 ↔ ¬ q ∣ 3 * p := by
  rw [through_one_iff_sum]
  constructor
  · intro h hd
    have h0 := h 0
    rw [phase_sum p hq, ite_eq_left hd, mul_zero, Real.cos_zero, mul_one] at h0
    exact hq.ne' (Nat.cast_eq_zero.mp h0)
  · intro hd y
    rw [phase_sum p hq, ite_eq_right hd]

theorem through_one_iff_reduced (hq : 0 < q) (hp : p.Coprime q) :
    Through edge μ q (step p q) 1 ↔ ¬ q ∣ 3 := by
  rw [through_one_iff hq]
  exact not_congr ⟨hp.symm.dvd_of_dvd_mul_right, fun hd ↦ dvd_mul_of_dvd_left hd _⟩

/-- The first-order tests pass at all reduced denominators above three. -/
theorem through_one_of_gt_three (hq : 3 < q) (hp : p.Coprime q) :
    Through edge μ q (step p q) 1 :=
  (through_one_iff_reduced (by omega) hp).mpr (Nat.not_dvd_of_pos_of_lt (by decide) hq)

/-- The third cosine example passes the first-order tests at every reduced
step with prime denominator above three. -/
theorem prime_first_order (μ : ℝ) (q : ℕ) (_hq : q.Prime) (h : 3 < q) (p : ℕ)
    (hp : p.Coprime q) : Through edge μ q (step p q) 1 :=
  through_one_of_gt_three h hp

/-- On any analytic anchored branch through zero of positive radius at
the reduced step with numerator one and denominator three, the first
derivative of the critical value is three times the third cosine mode. -/
theorem derivative_step_three (hr : 0 < r) (hu : Branch edge μ 3 y (step 1 3) r u) :
    HasDerivAt (fun s ↦ action edge μ 3 y (step 1 3) s (u s))
      (3 * Real.cos (3 * y)) 0 := by
  simpa using first_derivative_step (by decide : 0 < 3) hr hu

/-- At the omitted period the first derivative of the critical value is
`3 * cos (3*y)`, independently of the choice of analytic branch. -/
theorem derivative_three (hr : 0 < r) (hu : Branch edge μ 3 y (2 * Real.pi / 3) r u) :
    HasDerivAt (fun s ↦ action edge μ 3 y (2 * Real.pi / 3) s (u s))
      (3 * Real.cos (3 * y)) 0 := by
  have hstep : step 1 3 = 2 * Real.pi / 3 := by simp [step]
  rw [← hstep] at hu ⊢
  exact derivative_step_three hr hu

theorem exists_derivative_three (μ y : ℝ) :
    ∃ r > 0, ∃ u, Branch edge μ 3 y (2 * Real.pi / 3) r u ∧
      deriv (fun s ↦ action edge μ 3 y (2 * Real.pi / 3) s (u s)) 0 =
        3 * Real.cos (3 * y) := by
  obtain ⟨r, hr, u, hu⟩ := exists_branch μ y (2 * Real.pi / 3) 3
  exact ⟨r, hr, u, hu, (derivative_three hr hu).deriv⟩

theorem not_through_three (μ : ℝ) {n : ℕ} (hn : 1 ≤ n) :
    ¬ Through edge μ 3 (2 * Real.pi / 3) n := by
  intro h
  obtain ⟨r, hr, u, hu, hj⟩ := h 0
  have hd := hj 1 hn
  rw [iteratedDeriv_one, (derivative_three hr hu).deriv] at hd
  norm_num at hd

theorem not_all_tests (μ : ℝ) {I : Set ℝ} (ht : 2 * Real.pi / 3 ∈ I) :
    ¬ (∀ p q : ℕ, 0 < q → p.Coprime q → step p q ∈ I → ∀ n, Through edge μ q (step p q) n) := by
  intro h
  apply not_through_three μ (n := 1) le_rfl
  simpa [step] using h 1 3 (by decide) (by decide) (by simpa [step] using ht) 1

theorem not_uniform (μ : ℝ) {I : Set ℝ} (ht : 2 * Real.pi / 3 ∈ I) :
    ¬ UniformVanishing edge μ I := fun h ↦ not_all_tests μ ht (all_tests_of_uniform h)

theorem not_normal (μ : ℝ) {I : Set ℝ} (ht : 2 * Real.pi / 3 ∈ I) :
    ¬ NormalForm edge μ I := fun h ↦ not_uniform μ ht (normal_implies_vanishing h)

end PrimePeriod.FirstOrder
