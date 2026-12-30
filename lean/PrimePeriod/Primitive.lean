-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Mathlib

@[expose] public section

/-!
# Lemma 4.1 

We represent a cyclic list by its periodic extension to the integers. Averaging
q₀ consecutive sites smooths the data over a rational orbit. The phase primitive
is invariant under the limiting step, so its sampled increment only sees the
small change in the step. The increment of the moving average is exactly the
q₀-site increment divided by q₀.

* `block_approx` compares the two increments using uniform continuity.
* `sampled_mean_uniform` sums the comparison over the cycle. Apply it to
  both f and its primitive to control the two centering constants.
* `primitive_uniform` is the finite estimate for both orientations.
* `primitive_families` gives convergence uniform over parameters and sites.
* `lemma_4_1` allows varying initial phases. `lemma_4_1_reduced` uses a
  reduced limiting step and tests the errors on just one cycle.
-/

noncomputable section
namespace PrimePeriod.Primitive

open Finset Function Filter MeasureTheory
open scoped Topology

/-- The average indexed from zero. -/
def mean (r : ℕ) (u : ℕ → ℝ) : ℝ := (∑ j ∈ range r, u j) / r

/-- Average of a moving block, including its starting site. -/
def block (r : ℕ) (a : ℤ → ℝ) (i : ℤ) : ℝ := mean r (fun j => a (i + j))

def cyclicMean (q : ℕ) (a : ℤ → ℝ) : ℝ := block q a 0

def sample (t y : ℝ) (f : ℝ → ℝ) (i : ℤ) : ℝ := f (y + i * t)

/-- The projection Π for a step of denominator r. -/
def project (r : ℕ) (s : ℝ) (f : ℝ → ℝ) (x : ℝ) : ℝ :=
  mean r (fun j => f (x + j * s))

def circleMean (f : ℝ → ℝ) : ℝ := (∫ x in 0..((2 : ℕ) : ℝ) * Real.pi, f x) / (((2 : ℕ) : ℝ) * Real.pi)

def forward (ν : ℝ) (a : ℤ → ℝ) (i : ℤ) : ℝ := (a (i + 1) - a i) / ν

def backward (ν : ℝ) (a : ℤ → ℝ) (i : ℤ) : ℝ := (a i - a (i - 1)) / ν

variable {r q : ℕ} {s t ν y : ℝ} {a b : ℤ → ℝ} {f : ℝ → ℝ}

theorem mean_const (hr : 0 < r) (c : ℝ) : mean r (fun _ => c) = c := by
  have hr' : (r : ℝ) ≠ 0 := by positivity
  simp [mean, nsmul_eq_mul, mul_div_cancel_left₀ _ hr']

theorem mean_sub (r : ℕ) (u v : ℕ → ℝ) :
    mean r (fun j => u j - v j) = mean r u - mean r v := by
  simp only [mean, sum_sub_distrib, sub_div]

theorem mean_bound {u : ℕ → ℝ} {e : ℝ} (hr : 0 < r) (hu : ∀ j < r, |u j| ≤ e) :
    |mean r u| ≤ e := by
  have hr' : (0 : ℝ) < r := by exact_mod_cast hr
  rw [mean, abs_div, abs_of_pos hr', div_le_iff₀ hr']
  calc
    _ ≤ ∑ j ∈ range r, |u j| := abs_sum_le_sum_abs _ _
    _ ≤ ∑ _j ∈ range r, e := sum_le_sum fun j hj => hu j (mem_range.mp hj)
    _ = e * r := by simp [nsmul_eq_mul, mul_comm]

theorem mean_close {u v : ℕ → ℝ} {e : ℝ} (hr : 0 < r) (h : ∀ j < r, |u j - v j| ≤ e) :
    |mean r u - mean r v| ≤ e := by
  rw [← mean_sub]
  exact mean_bound hr h

theorem block_sub (r : ℕ) (a b : ℤ → ℝ) (i : ℤ) :
    block r (fun k => a k - b k) i = block r a i - block r b i :=
  mean_sub r _ _

theorem block_periodic (ha : Periodic a (q : ℤ)) (r : ℕ) :
    Periodic (block r a) (q : ℤ) := by
  intro i
  simp only [block, add_right_comm i (q : ℤ), ha _]

theorem block_increment (r : ℕ) (a : ℤ → ℝ) (i : ℤ) :
    block r a (i + 1) - block r a i = (a (i + r) - a i) / r := by
  unfold block mean
  rw [← sub_div, ← sum_sub_distrib]
  congr 1
  simpa only [Nat.cast_zero, add_zero, Nat.cast_add, Nat.cast_one, ← add_assoc,
    add_right_comm i (1 : ℤ)] using sum_range_sub (fun j : ℕ => a (i + j)) r

theorem block_succ (ha : Periodic a (q : ℤ)) : Periodic (block q a) 1 := by
  intro i
  apply sub_eq_zero.mp
  rw [block_increment, ha i, sub_self, zero_div]

theorem block_eq_mean (ha : Periodic a (q : ℤ)) (i : ℤ) : block q a i = cyclicMean q a := by
  simpa only [cyclicMean, Int.cast_id, mul_one] using (block_succ ha).int_mul_eq i

theorem cyclicMean_block (ha : Periodic a (q : ℤ)) (r : ℕ) (hr : 0 < r) :
    cyclicMean q (block r a) = cyclicMean q a := by
  have h : cyclicMean q (block r a) = mean r (fun j => block q a (j : ℤ)) := by
    simp only [cyclicMean, block, mean, zero_add, ← sum_div]
    rw [sum_comm, div_right_comm]
    simp only [add_comm]
  rw [h]
  simp only [block_eq_mean ha, mean_const hr]

theorem cyclicMean_forward (ha : Periodic a (q : ℤ)) (ν : ℝ) :
    cyclicMean q (forward ν a) = 0 := by
  unfold cyclicMean block mean forward
  simp only [zero_add, ← sum_div]
  have h := sum_range_sub (fun j : ℕ => a j) q
  simp only [Nat.cast_zero, ha.eq, sub_self, Nat.cast_add, Nat.cast_one] at h
  rw [h, zero_div, zero_div]

/-- Closure of the orbit. Neither minimality nor primality is needed. -/
def Closes (q : ℕ) (t : ℝ) : Prop := ∃ p : ℤ, (q : ℝ) * t = p * (((2 : ℕ) : ℝ) * Real.pi)

theorem closes_rat (hq : 0 < q) (p : ℕ) : Closes q (2 * Real.pi * p / q) := by
  refine ⟨p, ?_⟩
  push_cast
  have hq' : (q : ℝ) ≠ 0 := by positivity
  field_simp

theorem sample_periodic (ht : Closes q t) (hp : Periodic f (2 * Real.pi)) (y : ℝ) :
    Periodic (sample t y f) (q : ℤ) := by
  obtain ⟨p, h⟩ := ht
  intro i
  simp only [sample, Int.cast_add, Int.cast_natCast, add_mul, ← add_assoc, h, Nat.cast_ofNat, hp.int_mul p _]

theorem block_sample (r : ℕ) (t y : ℝ) (f : ℝ → ℝ) (i : ℤ) :
    block r (sample t y f) i = project r t f (y + i * t) := by
  simp only [block, sample, project, Int.cast_add, Int.cast_natCast, add_mul, ← add_assoc]

theorem project_step (hs : Closes r s) (hp : Periodic f (2 * Real.pi)) :
    Periodic (project r s f) s := by
  intro x
  simpa only [block_sample, Int.cast_one, one_mul, Int.cast_zero, zero_mul, add_zero]
    using (block_succ (sample_periodic hs hp x)).eq

theorem project_periodic (hp : Periodic f (2 * Real.pi)) (r : ℕ) (s : ℝ) :
    Periodic (project r s f) (2 * Real.pi) := by
  intro x
  simp only [project, add_right_comm x (2 * Real.pi), hp _]

theorem periodic_bound (hf : Continuous f) (hp : Periodic f (2 * Real.pi)) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ x, |f x| ≤ M := by
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (s := Set.Icc 0 (2 * Real.pi)) hf.continuousOn
  refine ⟨M, (norm_nonneg _).trans (hM 0 ⟨le_rfl, Real.two_pi_pos.le⟩), fun x => ?_⟩
  obtain ⟨z, hz, h⟩ := hp.exists_mem_Ico₀ Real.two_pi_pos x
  rw [h, ← Real.norm_eq_abs]
  exact hM z ⟨hz.1, hz.2.le⟩

theorem periodic_uniform (hf : Continuous f) (hp : Periodic f (2 * Real.pi)) :
    UniformContinuous f := by
  apply Metric.uniformContinuous_iff.mpr
  intro ε hε
  have hu := isCompact_Icc.uniformContinuousOn_of_continuous
    (s := Set.Icc (-1) (2 * Real.pi + 1)) hf.continuousOn
  obtain ⟨δ, hδ, hd⟩ := Metric.uniformContinuousOn_iff.mp hu ε hε
  refine ⟨min δ 1, by positivity, ?_⟩
  intro x z hxz
  obtain ⟨n, ⟨hn, hn'⟩, _⟩ := existsUnique_zsmul_near_of_pos' Real.two_pi_pos x
  obtain ⟨h1, h2⟩ := lt_min_iff.mp hxz
  rw [Real.dist_eq, abs_lt] at h2
  have hx : x - n • (2 * Real.pi) ∈ Set.Icc (-1) (2 * Real.pi + 1) :=
    ⟨by linarith, by linarith⟩
  have hz : z - n • (2 * Real.pi) ∈ Set.Icc (-1) (2 * Real.pi + 1) :=
    ⟨by linarith, by linarith⟩
  have h := hd _ hx _ hz (by simpa only [dist_sub_right] using h1)
  simpa only [hp.sub_zsmul_eq] using h

def center (f : ℝ → ℝ) (x : ℝ) : ℝ := f x - circleMean f

theorem center_continuous (hf : Continuous f) : Continuous (center f) :=
  hf.sub continuous_const

theorem integral_center (hf : Continuous f) : (∫ x in 0..2 * Real.pi, center f x) = 0 := by
  unfold center
  rw [intervalIntegral.integral_sub (hf.intervalIntegrable _ _) intervalIntegrable_const,
      intervalIntegral.integral_const, smul_eq_mul, sub_zero, circleMean, Nat.cast_ofNat,
      mul_div_cancel₀ _ Real.two_pi_pos.ne', sub_self]

theorem mean_center (hf : Continuous f) : circleMean (center f) = 0 := by
  rw [circleMean, Nat.cast_ofNat, integral_center hf, zero_div]

/-- Integrate after removing the constant mode, to obtain a periodic function. -/
def integralProfile (f : ℝ → ℝ) (x : ℝ) : ℝ := ∫ u in 0..x, center f u

theorem integralProfile_periodic (hf : Continuous f) (hp : Periodic f (2 * Real.pi)) :
    Periodic (integralProfile f) (2 * Real.pi) := by
  have h : Periodic (center f) (2 * Real.pi) := fun x => by simp only [center, hp x]
  intro x
  rw [integralProfile, h.intervalIntegral_add_eq_add 0 x
    (fun u v => (center_continuous hf).intervalIntegrable u v), zero_add, integral_center hf,
    add_zero, integralProfile]

theorem integralProfile_deriv (hf : Continuous f) (x : ℝ) :
    HasDerivAt (integralProfile f) (center f x) x :=
  intervalIntegral.integral_hasDerivAt_right ((center_continuous hf).intervalIntegrable _ _)
    (center_continuous hf).aestronglyMeasurable.stronglyMeasurableAtFilter
    (center_continuous hf).continuousAt

theorem project_integral_deriv (hr : 0 < r) (hf : Continuous f) (s x : ℝ) :
    HasDerivAt (project r s (integralProfile f)) (project r s f x - circleMean f) x := by
  have h := HasDerivAt.fun_sum (u := range r)
    (A := fun (j : ℕ) (z : ℝ) => integralProfile f (z + j * s))
    (A' := fun j => center f (x + j * s))
    (fun j _ => HasDerivAt.comp_add_const x _ (integralProfile_deriv hf _))
  have h' : HasDerivAt (project r s (integralProfile f)) (project r s (center f) x) x :=
    h.div_const r
  simpa only [project, center, mean_sub, mean_const hr] using h'

/-- The same fixed profile is used for every phase, list, and perturbed step. -/
def primitive (r : ℕ) (s : ℝ) (f : ℝ → ℝ) : ℝ → ℝ :=
  center (project r s (integralProfile f))

theorem primitive_deriv (hr : 0 < r) (hf : Continuous f) (s x : ℝ) :
    HasDerivAt (primitive r s f) (project r s f x - circleMean f) x :=
  (project_integral_deriv hr hf s x).sub_const _

theorem primitive_continuous (hr : 0 < r) (hf : Continuous f) (s : ℝ) :
    Continuous (primitive r s f) :=
  continuous_iff_continuousAt.mpr fun x => (primitive_deriv hr hf s x).continuousAt

theorem primitive_mean (hr : 0 < r) (hf : Continuous f) (s : ℝ) :
    circleMean (primitive r s f) = 0 :=
  mean_center (continuous_iff_continuousAt.mpr fun x =>
    (project_integral_deriv hr hf s x).continuousAt)

theorem primitive_periodic (hf : Continuous f) (hp : Periodic f (2 * Real.pi)) (r : ℕ) (s : ℝ) :
    Periodic (primitive r s f) (2 * Real.pi) := by
  intro x
  simp only [primitive, center, project_periodic (integralProfile_periodic hf hp) r s x]

theorem primitive_step (hs : Closes r s) (hf : Continuous f) (hp : Periodic f (2 * Real.pi)) :
    Periodic (primitive r s f) s := by
  intro x
  simp only [primitive, center, project_step hs (integralProfile_periodic hf hp) x]

/-- Bézout gives the phase period T when the limiting fraction is reduced. -/
theorem period_reduced {p : ℕ} (hr : 0 < r) (hpr : p.Coprime r)
    (hs : Periodic f (2 * Real.pi * p / r)) (hp : Periodic f (2 * Real.pi)) :
    Periodic f (2 * Real.pi / r) := by
  have h : (1 : ℝ) = p * (p.gcdA r : ℝ) + r * (p.gcdB r : ℝ) := by
    have hz := Nat.gcd_eq_gcd_ab p r
    rw [hpr.gcd_eq_one] at hz
    exact_mod_cast hz
  have hr' : (r : ℝ) ≠ 0 := by positivity
  have e : (p.gcdA r : ℝ) * (2 * Real.pi * p / r) + (p.gcdB r : ℝ) * (2 * Real.pi) =
      2 * Real.pi / r := by
    field_simp
    linear_combination -h
  rw [← e]
  exact (hs.int_mul _).add_period (hp.int_mul _)

theorem primitive_period_reduced {p : ℕ} (hr : 0 < r) (hpr : p.Coprime r)
    (hf : Continuous f) (hp : Periodic f (2 * Real.pi)) :
    Periodic (primitive r (2 * Real.pi * p / r) f) (2 * Real.pi / r) :=
  period_reduced hr hpr (primitive_step (closes_rat hr p) hf hp)
    (primitive_periodic hf hp _ _)

/-- Small changes of the step move every sample in one fixed block only a
small distance. The point c may be anywhere in the interval of the increment. -/
theorem project_close (hr : 0 < r) (hu : UniformContinuous f) (ε : ℝ) (hε : 0 < ε) :
    ∃ δ > 0, ∀ ν : ℝ, 0 < ν → ν < δ → ∀ s x c : ℝ, c ∈ Set.Ioo x (x + ν) →
      |project r (s + ν) f x - project r s f c| ≤ ε := by
  obtain ⟨d, hd, h⟩ := Metric.uniformContinuous_iff.mp hu ε hε
  have hr' : (0 : ℝ) < r := by positivity
  refine ⟨d / r, by positivity, ?_⟩
  intro ν hν hδ s x c hc
  have hrd : ν * r < d := (lt_div_iff₀ hr').mp hδ
  apply mean_close hr
  intro j hj
  have hjr : (j : ℝ) < r := by exact_mod_cast hj
  have h₁ : (j : ℝ) * ν < d := by
    rw [mul_comm]
    exact (mul_lt_mul_of_pos_left hjr hν).trans hrd
  have h₂ : ν < d :=
    (le_mul_of_one_le_right hν.le (by exact_mod_cast hr : (1 : ℝ) ≤ r)).trans_lt hrd
  have hdist : dist (x + j * (s + ν)) (c + j * s) < d := by
    rw [Real.dist_eq, abs_lt]
    constructor
    · linarith [hc.2, show 0 ≤ (j : ℝ) * ν by positivity]
    · linarith [hc.1]
  simpa only [Real.dist_eq] using (h hdist).le

/-- One block estimate, uniform over all phases and all sites. -/
theorem block_approx (hr : 0 < r) (hs : Closes r s) (hf : Continuous f)
    (hp : Periodic f (2 * Real.pi)) (ε : ℝ) (hε : 0 < ε) :
    ∃ δ > 0, ∀ ν : ℝ, 0 < ν → ν < δ → ∀ (y : ℝ) (i : ℤ),
      |block r (sample (s + ν) y f) i -
        (forward ν (sample (s + ν) y (primitive r s f)) i + circleMean f)| ≤ ε := by
  obtain ⟨δ, hδ, hd⟩ := project_close hr (periodic_uniform hf hp) ε hε
  refine ⟨δ, hδ, ?_⟩
  intro ν hν hsmall y i
  let x : ℝ := y + i * (s + ν)
  obtain ⟨c, hc, he⟩ := exists_hasDerivAt_eq_slope (primitive r s f)
    (fun z => project r s f z - circleMean f) (show x < x + ν by linarith)
    (primitive_continuous hr hf s).continuousOn (fun z _ => primitive_deriv hr hf s z)
  have hi : y + ((i + 1 : ℤ) : ℝ) * (s + ν) = (x + ν) + s := by
    dsimp [x]
    push_cast
    ring
  rw [block_sample, forward, sample, sample, hi, primitive_step hs hf hp (x + ν)]
  rw [add_sub_cancel_left] at he
  change |project r (s + ν) f x -
    ((primitive r s f (x + ν) - primitive r s f x) / ν + circleMean f)| ≤ ε
  rw [← he, sub_add_cancel]
  exact hd ν hν hsmall s x c hc

theorem cyclicMean_close {ε : ℝ} (hq : 0 < q) (h : ∀ i, |a i - b i| ≤ ε) :
    |cyclicMean q a - cyclicMean q b| ≤ ε :=
  mean_close hq (fun j _ => h (0 + j))

theorem cyclicMean_add_const (hq : 0 < q) (a : ℤ → ℝ) (c : ℝ) :
    cyclicMean q (fun i => a i + c) = cyclicMean q a + c := by
  simp only [cyclicMean, block, mean, sum_add_distrib, add_div]
  congr 1
  exact mean_const hq c

/-- Summing the block estimate around the cycle cancels the increment exactly.
In particular, this sampling theorem needs no bound on qν. -/
theorem sampled_mean_uniform (hr : 0 < r) (hs : Closes r s) (hf : Continuous f)
    (hp : Periodic f (2 * Real.pi)) (ε : ℝ) (hε : 0 < ε) :
    ∃ δ > 0, ∀ ν : ℝ, 0 < ν → ν < δ → ∀ q : ℕ, 0 < q → Closes q (s + ν) →
      ∀ y : ℝ, |cyclicMean q (sample (s + ν) y f) - circleMean f| ≤ ε := by
  obtain ⟨δ, hδ, hd⟩ := block_approx hr hs hf hp ε hε
  refine ⟨δ, hδ, ?_⟩
  intro ν hν hsmall q hq ht y
  have h := cyclicMean_close (a := block r (sample (s + ν) y f))
    (b := fun i => forward ν (sample (s + ν) y (primitive r s f)) i + circleMean f)
    hq (hd ν hν hsmall y)
  rw [cyclicMean_block (sample_periodic ht hp y) r hr, cyclicMean_add_const hq,
      cyclicMean_forward (sample_periodic ht (primitive_periodic hf hp r s) y), zero_add] at h
  exact h

/-! ## Quantitative inversion on a finite cycle -/

theorem forward_block (r : ℕ) (ν : ℝ) (a : ℤ → ℝ) (i : ℤ) :
    forward ν (block r a) i = block r (forward ν a) i := by
  simp only [forward, block, mean, ← sum_div, ← sub_div, ← sum_sub_distrib,
    add_right_comm i (1 : ℤ)]
  rw [div_right_comm]

theorem forward_sub (ν : ℝ) (a b : ℤ → ℝ) (i : ℤ) :
    forward ν (fun j => a j - b j) i = forward ν a i - forward ν b i := by
  simp only [forward, ← sub_div]
  ring

theorem step_bound {B : ℝ} (hν : 0 < ν) (h : ∀ i, |forward ν a i| ≤ B) (i : ℤ) :
    |a (i + 1) - a i| ≤ ν * B := by
  have hi := h i
  rw [forward, abs_div, abs_of_pos hν, div_le_iff₀ hν, mul_comm B] at hi
  exact hi

theorem path_bound {B : ℝ} (hν : 0 < ν) (h : ∀ i, |forward ν a i| ≤ B)
    (i : ℤ) (j : ℕ) : |a (i + j) - a i| ≤ j * ν * B := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [Nat.cast_succ, ← add_assoc]
    refine (abs_sub_le _ (a (i + j)) _).trans ?_
    exact (add_le_add (step_bound hν h _) ih).trans (by push_cast; exact le_of_eq (by ring))

theorem block_bound {B : ℝ} (hr : 0 < r) (hν : 0 < ν) (h : ∀ i, |forward ν a i| ≤ B)
    (i : ℤ) : |block r a i - a i| ≤ r * ν * B := by
  have hB := (abs_nonneg _).trans (h i)
  have hm : |block r a i - mean r (fun _ => a i)| ≤ r * ν * B := by
    apply mean_close hr
    intro j hj
    exact (path_bound hν h i j).trans (by gcongr)
  rwa [mean_const hr] at hm

/-- Sup norm estimate for the inverse on centered lists. -/
theorem centered_bound {B : ℝ} (hq : 0 < q) (ha : Periodic a (q : ℤ))
    (hν : 0 < ν) (h : ∀ i, |forward ν a i| ≤ B) (i : ℤ) :
    |a i - cyclicMean q a| ≤ q * ν * B := by
  rw [abs_sub_comm, ← block_eq_mean ha i]
  exact block_bound hq hν h i

/-- Either orientation on the entire cycle, with one uniform error bound. -/
def Fits (ν : ℝ) (a g : ℤ → ℝ) (e : ℝ) : Prop :=
  (∀ i, |forward ν a i - g i| ≤ e) ∨ (∀ i, |backward ν a i - g i| ≤ e)

variable {e M K : ℝ} {g G : ℤ → ℝ}

/-- For backward data shift the list one site, keeping the forcing phase fixed. -/
theorem orient (ha : Periodic a (q : ℤ)) (hν : 0 < ν)
    (hg : ∀ i, |g i| ≤ M) (h : Fits ν a g e) :
    ∃ b : ℤ → ℝ, Periodic b (q : ℤ) ∧ cyclicMean q b = cyclicMean q a ∧
      (∀ i, |forward ν b i - g i| ≤ e) ∧ (∀ i, |forward ν b i| ≤ M + e) ∧
      ∀ i, |a i - b i| ≤ ν * (M + e) := by
  have hb : ∀ b : ℤ → ℝ, (∀ i, |forward ν b i - g i| ≤ e) →
      ∀ i, |forward ν b i| ≤ M + e := by
    intro b hbg i
    simpa only [sub_zero, add_comm e] using
      (abs_sub_le (forward ν b i) (g i) 0).trans
        (add_le_add (hbg i) (by simpa using hg i : |g i - 0| ≤ M))
  rcases h with h | h
  · refine ⟨a, ha, rfl, h, hb a h, fun i => ?_⟩
    rw [sub_self, abs_zero]
    exact mul_nonneg hν.le ((abs_nonneg _).trans (hb a h i))
  · let b : ℤ → ℝ := fun i => a (i - 1)
    have he (i : ℤ) : b (i + 1) = a i := by simp [b]
    have hd (i : ℤ) : |forward ν b i - g i| ≤ e := by
      rw [forward, he]
      exact h i
    have hm : cyclicMean q b = cyclicMean q a := by
      rw [cyclicMean, show block q b 0 = block q a (-1) from by
        simp only [block, b, add_zero, sub_eq_add_neg, add_comm]]
      exact block_eq_mean ha _
    refine ⟨b, ha.sub_const 1, hm, hd, hb b hd, fun i => ?_⟩
    simpa only [he] using step_bound hν (hb b hd) i

/-- If the mean and primitive comparison errors are at most e, a cyclic
solution has small mean forcing and a uniformly controlled centered error. -/
theorem cycle_estimate {m : ℝ} (hr : 0 < r) (hq : 0 < q) (hν : 0 < ν)
    (ha : Periodic a (q : ℤ)) (hG : Periodic G (q : ℤ)) (hg : ∀ i, |g i| ≤ M)
    (hfit : Fits ν a g e) (hmean : |cyclicMean q g - m| ≤ e) (hzero : |cyclicMean q G| ≤ e)
    (hcomp : ∀ i, |block r g i - (forward ν G i + m)| ≤ e) :
    |m| ≤ 2 * e ∧ ∀ i, |a i - cyclicMean q a - G i| ≤
      (r + 1 : ℝ) * ν * (M + e) + q * ν * (4 * e) + e := by
  obtain ⟨b, hb, hba, hd, hd', hc⟩ := orient ha hν hg hfit
  have hm : |m| ≤ 2 * e := by
    have hcyc := cyclicMean_close (a := forward ν b) (b := g) hq hd
    rw [cyclicMean_forward hb] at hcyc
    simpa only [zero_sub, abs_neg, two_mul] using
      (abs_sub_le 0 (cyclicMean q g) m).trans (add_le_add hcyc hmean)
  refine ⟨hm, ?_⟩
  let d : ℤ → ℝ := fun i => block r b i - G i
  have hdp : Periodic d (q : ℤ) := (block_periodic hb r).sub hG
  have hder (i : ℤ) : |forward ν d i| ≤ 4 * e := by
    have h₁ : |block r (forward ν b) i - block r g i| ≤ e :=
      mean_close hr (fun j _ => hd (i + j))
    have h₂ : |block r g i - forward ν G i| ≤ e + 2 * e := by
      refine (abs_sub_le _ (forward ν G i + m) _).trans (add_le_add (hcomp i) ?_)
      simpa only [add_sub_cancel_left] using hm
    unfold d
    rw [forward_sub, forward_block]
    exact (abs_sub_le _ (block r g i) _).trans ((add_le_add h₁ h₂).trans (by linarith))
  intro i
  have hosc := centered_bound hq hdp hν hder i
  have hdm : cyclicMean q d = cyclicMean q a - cyclicMean q G := by
    unfold cyclicMean d
    rw [block_sub]
    change cyclicMean q (block r b) - _ = _
    rw [cyclicMean_block hb r hr, hba]
    rfl
  rw [hdm] at hosc
  dsimp only [d] at hosc
  have hblock := block_bound hr hν hd' i
  obtain ⟨h₁, h₂⟩ := abs_le.mp (hc i)
  obtain ⟨h₃, h₄⟩ := abs_le.mp hblock
  obtain ⟨h₅, h₆⟩ := abs_le.mp hosc
  obtain ⟨h₇, h₈⟩ := abs_le.mp hzero
  rw [abs_le]
  constructor <;> linarith

theorem Fits.mono {d : ℝ} (h : Fits ν a g d) (hde : d ≤ e) : Fits ν a g e :=
  h.imp (fun h i => (h i).trans hde) (fun h i => (h i).trans hde)

/-- For periodic data it suffices to check one full list of representatives. -/
theorem fits_of_cycle (hq : 0 < q) (ha : Periodic a (q : ℤ)) (hg : Periodic g (q : ℤ))
    (h : (∀ j : ℕ, j < q → |forward ν a j - g j| ≤ e) ∨
         (∀ j : ℕ, j < q → |backward ν a j - g j| ≤ e)) :
    Fits ν a g e := by
  have extend (u : ℤ → ℝ) (hu : Periodic u (q : ℤ))
      (he : ∀ j : ℕ, j < q → |u j - g j| ≤ e) (i : ℤ) : |u i - g i| ≤ e := by
    have hp : Periodic (fun k => u k - g k) (q : ℤ) := hu.sub hg
    obtain ⟨k, hk, heq⟩ := hp.exists_mem_Ico₀ (by positivity) i
    rw [heq]
    have hk₁ := hk.1
    have hk₂ := hk.2
    simpa only [Int.toNat_of_nonneg hk₁] using he k.toNat (by omega)
  rcases h with h | h
  · left
    exact extend _ (fun i => by simp only [forward, add_right_comm i (q : ℤ), ha _]) h
  · right
    exact extend _ (fun i => by simp only [backward, sub_eq_add_neg,
      add_right_comm i (q : ℤ), ha _]) h

/-! ## Uniform and asymptotic statements -/

/-- Uniform finite form of Lemma 4.1. The same tolerance works simultaneously
for both orientations, every closed perturbed orbit, every starting phase,
every periodic list, and all indices. No zero mean assumption on f is made. -/
theorem primitive_uniform (hr : 0 < r) (hs : Closes r s) (hf : Continuous f)
    (hp : Periodic f (2 * Real.pi)) (hK : 0 ≤ K) (ε : ℝ) (hε : 0 < ε) :
    ∃ δ > 0, ∀ ν : ℝ, 0 < ν → ν < δ → ∀ q : ℕ, 0 < q → Closes q (s + ν) →
      q * ν ≤ K → ∀ (y : ℝ) (a : ℤ → ℝ), Periodic a (q : ℤ) →
      Fits ν a (sample (s + ν) y f) δ →
      |circleMean f| < ε ∧ ∀ i, |a i - cyclicMean q a -
        sample (s + ν) y (primitive r s f) i| < ε := by
  let η := min 1 (ε / (4 * K + 3))
  have hη : 0 < η := by unfold η; positivity
  have hη₁ : η ≤ 1 := min_le_left _ _
  have hηε : η * (4 * K + 3) ≤ ε :=
    (le_div_iff₀ (by positivity : 0 < 4 * K + 3)).mp (min_le_right _ _)
  obtain ⟨M, hM, hbound⟩ := periodic_bound hf hp
  obtain ⟨d₁, h₁, hcomp⟩ := block_approx hr hs hf hp η hη
  obtain ⟨d₂, h₂, hm⟩ := sampled_mean_uniform hr hs hf hp η hη
  obtain ⟨d₃, h₃, hG⟩ := sampled_mean_uniform hr hs
    (primitive_continuous hr hf s) (primitive_periodic hf hp r s) η hη
  let δ := min η (min d₁ (min d₂ (min d₃ (η / ((r + 1 : ℝ) * (M + 1))))))
  refine ⟨δ, by unfold δ; positivity, ?_⟩
  intro ν hν hsmall q hq ht hqν y a ha hfit
  have hδ : δ ≤ η := min_le_left _ _
  obtain ⟨_, hν₁, hν₂, hν₃, hν₄⟩ := (by
    simpa only [δ, lt_min_iff] using hsmall :
      ν < η ∧ ν < d₁ ∧ ν < d₂ ∧ ν < d₃ ∧ ν < η / ((r + 1 : ℝ) * (M + 1)))
  have hzero := hG ν hν hν₃ q hq ht y
  rw [primitive_mean hr hf, sub_zero] at hzero
  obtain ⟨havg, herr⟩ := cycle_estimate hr hq hν ha
    (sample_periodic ht (primitive_periodic hf hp r s) y)
    (fun i => hbound (y + i * (s + ν))) (hfit.mono hδ)
    (hm ν hν hν₂ q hq ht y) hzero (hcomp ν hν hν₁ y)
  have hshort : (r + 1 : ℝ) * ν * (M + η) ≤ η := by
    calc
      _ ≤ (r + 1 : ℝ) * ν * (M + 1) := by gcongr
      _ = ν * ((r + 1 : ℝ) * (M + 1)) := by ring
      _ ≤ η := ((lt_div_iff₀ (by positivity)).mp hν₄).le
  have hlong := mul_le_mul_of_nonneg_right hqν (show 0 ≤ 4 * η by positivity)
  constructor
  · linarith [mul_nonneg hK hη.le]
  · intro i
    exact (herr i).trans_lt (by linarith)

section Limits

variable {ι : Type*} {l : Filter ι} {Q : ι → ℕ} {t : ι → ℝ}

/-- The step gap becomes small from the two hypotheses on the denominators. -/
theorem eventually_gap_lt (hq : Tendsto Q l atTop)
    (hbound : ∀ᶠ n in l, (Q n : ℝ) * (t n - s) ≤ K) {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ n in l, 0 < Q n ∧ t n - s < δ := by
  have hq' : Tendsto (fun n => (Q n : ℝ)) l atTop := tendsto_natCast_atTop_atTop.comp hq
  filter_upwards [hq.eventually (eventually_gt_atTop 0),
    hq'.eventually (eventually_gt_atTop (K / δ)), hbound] with n hn hn' hK
  refine ⟨hn, ?_⟩
  exact lt_of_mul_lt_mul_left (hK.trans_lt ((div_lt_iff₀ hδ).mp hn')) (by positivity)

/-- The sampled mean converges uniformly in the initial phase. -/
theorem sampled_mean_tendsto (hr : 0 < r) (hs : Closes r s) (hf : Continuous f)
    (hp : Periodic f (2 * Real.pi)) (hq : Tendsto Q l atTop)
    (hbound : ∀ᶠ n in l, (Q n : ℝ) * (t n - s) ≤ K)
    (ht : ∀ᶠ n in l, s < t n ∧ Closes (Q n) (t n)) :
    TendstoUniformly (fun n y => cyclicMean (Q n) (sample (t n) y f))
      (fun _ => circleMean f) l := by
  apply Metric.tendstoUniformly_iff.mpr
  intro ε hε
  obtain ⟨δ, hδ, hd⟩ := sampled_mean_uniform hr hs hf hp (ε / 2) (by positivity)
  filter_upwards [eventually_gap_lt hq hbound hδ, ht] with n hn ht'
  intro y
  have h := hd (t n - s) (sub_pos.mpr ht'.1) hn.2 (Q n) hn.1
  rw [add_sub_cancel] at h
  rw [Real.dist_eq, abs_sub_comm]
  exact (h ht'.2 y).trans_lt (by linarith)

variable [l.NeBot]

/-- Lemma 4.1 with arbitrary families of phases and lists. The orientation may
even vary with the parameter and the cycle. For a single list at each n see
`lemma_4_1`. The uniform limit is on the product of parameters and sites. -/
theorem primitive_families {X : Type*} [Nonempty X]
    {y : ι → X → ℝ} {a : ι → X → ℤ → ℝ}
    (hr : 0 < r) (hs : Closes r s) (hf : Continuous f) (hp : Periodic f (2 * Real.pi))
    (hq : Tendsto Q l atTop) (hbound : ∀ᶠ n in l, (Q n : ℝ) * (t n - s) ≤ K)
    (ht : ∀ᶠ n in l, s < t n ∧ Closes (Q n) (t n))
    (ha : ∀ᶠ n in l, ∀ x, Periodic (a n x) (Q n : ℤ))
    (hfit : ∀ ε > 0, ∀ᶠ n in l, ∀ x, Fits (t n - s) (a n x) (sample (t n) (y n x) f) ε) :
    circleMean f = 0 ∧ (∀ z, HasDerivAt (primitive r s f) (project r s f z) z) ∧
    circleMean (primitive r s f) = 0 ∧ Periodic (primitive r s f) (2 * Real.pi) ∧
    Periodic (primitive r s f) s ∧
    TendstoUniformly (fun n (u : X × ℤ) => a n u.1 u.2 - cyclicMean (Q n) (a n u.1) -
      sample (t n) (y n u.1) (primitive r s f) u.2) (fun _ => 0) l := by
  have h (ε : ℝ) (hε : 0 < ε) : ∀ᶠ n in l, |circleMean f| < ε ∧
      ∀ x i, |a n x i - cyclicMean (Q n) (a n x) -
        sample (t n) (y n x) (primitive r s f) i| < ε := by
    obtain ⟨δ, hδ, hd⟩ := primitive_uniform hr hs hf hp
      (show 0 ≤ max K 0 from le_max_right _ _) ε hε
    filter_upwards [eventually_gap_lt hq hbound hδ, hbound, ht, ha, hfit δ hδ]
      with n hn hK ht' ha' he
    have hn' := hd (t n - s) (sub_pos.mpr ht'.1) hn.2 (Q n) hn.1
    rw [add_sub_cancel] at hn'
    have hx (x : X) := hn' ht'.2 (hK.trans (le_max_left _ _)) (y n x) (a n x) (ha' x) (he x)
    exact ⟨(hx (Classical.arbitrary X)).1, fun x => (hx x).2⟩
  have hzero : circleMean f = 0 := by
    by_contra hn
    obtain ⟨_, hlt, _⟩ := (h _ (abs_pos.mpr hn)).exists
    exact lt_irrefl _ hlt
  refine ⟨hzero, fun z => ?_, primitive_mean hr hf s, primitive_periodic hf hp r s,
    primitive_step hs hf hp, Metric.tendstoUniformly_iff.mpr ?_⟩
  · simpa only [hzero, sub_zero] using primitive_deriv hr hf s z
  · intro ε hε
    filter_upwards [h ε hε] with n hn
    intro u
    simpa only [Real.dist_eq, zero_sub, abs_neg] using hn.2 u.1 u.2

/-- Lemma 4.1 in the paper's notation, with `s = t₀`, `r = q₀` and
`ν = t n - s`. Both the forward and the backward hypothesis are in `Fits`.
The phase may vary along the sequence. -/
theorem lemma_4_1 {y : ι → ℝ} {a : ι → ℤ → ℝ}
    (hr : 0 < r) (hs : Closes r s) (hf : Continuous f) (hp : Periodic f (2 * Real.pi))
    (hq : Tendsto Q l atTop) (hbound : ∀ᶠ n in l, (Q n : ℝ) * (t n - s) ≤ K)
    (ht : ∀ᶠ n in l, s < t n ∧ Closes (Q n) (t n))
    (ha : ∀ᶠ n in l, Periodic (a n) (Q n : ℤ))
    (hfit : ∀ ε > 0, ∀ᶠ n in l, Fits (t n - s) (a n) (sample (t n) (y n) f) ε) :
    circleMean f = 0 ∧ (∀ z, HasDerivAt (primitive r s f) (project r s f z) z) ∧
    circleMean (primitive r s f) = 0 ∧ Periodic (primitive r s f) (2 * Real.pi) ∧
    Periodic (primitive r s f) s ∧
    TendstoUniformly (fun n i => a n i - cyclicMean (Q n) (a n) -
      sample (t n) (y n) (primitive r s f) i) (fun _ => 0) l := by
  obtain ⟨hm, hd, hc, hp', hs', hu⟩ := primitive_families
    (X := Unit) (y := fun n _ => y n) (a := fun n _ => a n)
    hr hs hf hp hq hbound ht (ha.mono fun _ h _ => h)
    (fun ε hε => (hfit ε hε).mono fun _ h _ => h)
  refine ⟨hm, hd, hc, hp', hs', Metric.tendstoUniformly_iff.mpr ?_⟩
  intro ε hε
  filter_upwards [Metric.tendstoUniformly_iff.mp hu ε hε] with n hn
  exact fun i => hn ((), i)


/-- A reduced rational limiting step and errors specified just for sites
0 through Q n - 1. The primitive has period 2π/r as in §4. -/
theorem lemma_4_1_reduced {p : ℕ} {y : ι → ℝ} {a : ι → ℤ → ℝ}
    (hr : 0 < r) (hpr : p.Coprime r) (hs : s = 2 * Real.pi * p / r)
    (hf : Continuous f) (hp : Periodic f (2 * Real.pi))
    (hq : Tendsto Q l atTop) (hbound : ∀ᶠ n in l, (Q n : ℝ) * (t n - s) ≤ K)
    (ht : ∀ᶠ n in l, s < t n ∧ Closes (Q n) (t n))
    (ha : ∀ᶠ n in l, Periodic (a n) (Q n : ℤ))
    (hfit : ∀ ε > 0, ∀ᶠ n in l,
      (∀ j : ℕ, j < Q n → |forward (t n - s) (a n) j - sample (t n) (y n) f j| ≤ ε) ∨
      (∀ j : ℕ, j < Q n → |backward (t n - s) (a n) j - sample (t n) (y n) f j| ≤ ε)) :
    circleMean f = 0 ∧ ∃ F : ℝ → ℝ, Periodic F (2 * Real.pi / r) ∧
      (∀ z, HasDerivAt F (project r s f z) z) ∧ circleMean F = 0 ∧
      TendstoUniformly (fun n i => a n i - cyclicMean (Q n) (a n) -
        sample (t n) (y n) F i) (fun _ => 0) l := by
  subst s
  have hfull : ∀ ε > 0, ∀ᶠ n in l, Fits (t n - 2 * Real.pi * p / r)
      (a n) (sample (t n) (y n) f) ε := by
    intro ε hε
    filter_upwards [hq.eventually (eventually_gt_atTop 0), ht, ha, hfit ε hε]
      with n hn hstep hcycle hdata
    exact fits_of_cycle hn hcycle (sample_periodic hstep.2 hp (y n)) hdata
  obtain ⟨hm, hd, hc, _, _, hu⟩ :=
    lemma_4_1 hr (closes_rat hr p) hf hp hq hbound ht ha hfull
  exact ⟨hm, _, primitive_period_reduced hr hpr hf hp, hd, hc, hu⟩

end Limits

end PrimePeriod.Primitive
