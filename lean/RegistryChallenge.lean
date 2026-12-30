-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Mathlib

/-!
# Prime periods and the analytic normal form

The discrete action uses phase y, step t, amplitude s and displacements u.
On an analytic stationary branch through zero displacement with both endpoint
displacements fixed at zero, test the critical value and its first n derivatives
for vanishing at zero amplitude at every initial phase. Reduced rational steps
are 2πp/q with nonnegative integer numerator and positive coprime denominator.
-/

@[expose] public section
noncomputable section

namespace PrimePeriod
open Set Filter Topology

section
open Finset

abbrev Edge := ℝ → ℝ → ℝ → ℝ → ℝ
abbrev Vertex := ℝ → ℝ → ℝ → ℝ

def phase (y t : ℝ) (i : ℕ) := y + i * t

def amp (μ s u : ℝ) := s * Real.exp (μ * u)

def action (L : Edge) (μ : ℝ) (q : ℕ) (y t s : ℝ) (u : ℕ → ℝ) : ℝ :=
  ∑ i ∈ range q, L (phase y t i + u i) (u (i+1) - u i) (amp μ s (u i)) t

/-- Fix both copies of the anchored vertex at zero displacement and impose
the critical equations at the interior sites. -/
def Anchored (L : Edge) (μ : ℝ) (q : ℕ) (y t s : ℝ) (u : ℕ → ℝ) : Prop :=
  u 0 = 0 ∧ u q = 0 ∧
  ∀ j, 0 < j → j < q →
    HasDerivAt (fun w ↦ action L μ q y t s (Function.update u j w)) 0 (u j)

def Branch (L : Edge) (μ : ℝ) (q : ℕ) (y t r : ℝ) (u : ℝ → ℕ → ℝ) : Prop :=
  (∀ i, u 0 i = 0) ∧ (∀ i, AnalyticOnNhd ℝ (fun s ↦ u s i) (Ioo (-r) r)) ∧
    ∀ s, |s| < r → Anchored L μ q y t s (u s)

def Through (L : Edge) (μ : ℝ) (q : ℕ) (t : ℝ) (n : ℕ) : Prop :=
  ∀ y : ℝ, ∃ r > 0, ∃ u, Branch L μ q y t r u ∧
    ∀ j ≤ n, iteratedDeriv j (fun s ↦ action L μ q y t s (u s)) 0 = 0

def Vanishes (L : Edge) (μ : ℝ) (q : ℕ) (y t r : ℝ) : Prop :=
  ∃ u, Branch L μ q y t r u ∧ ∀ s, |s| < r → action L μ q y t s (u s) = 0

def edgeMap (L : Edge) (x : ℝ × ℝ × ℝ × ℝ) := L x.1 x.2.1 x.2.2.1 x.2.2.2
def vertexMap (a : Vertex) (x : ℝ × ℝ × ℝ) := a x.1 x.2.1 x.2.2

/-- Joint analyticity at the base points and local 2π-periodicity in phase.
At zero amplitude the excess expansion starts with a negative quadratic term. -/
def Admissible (L : Edge) (I : Set ℝ) : Prop :=
  ∀ t ∈ I, ∀ y : ℝ, AnalyticAt ℝ (edgeMap L) (y,0,0,t) ∧
    (∀ᶠ v : ℝ × ℝ in 𝓝 (0,0), L (y+2*Real.pi) v.1 v.2 t = L y v.1 v.2 t) ∧
    L y 0 0 t = 0 ∧ deriv (fun d ↦ L y d 0 t) 0 = 0 ∧
    iteratedDeriv 2 (fun d ↦ L y d 0 t) 0 < 0

def transformed (L : Edge) (a : Vertex) (μ y d z t : ℝ) :=
  L (y + a y z t) (d + a (y+t+d) (amp μ z d) t - a y z t)
    (amp μ z (a y z t)) t

/-- Chart over a step set U. NormalForm takes U to be a neighborhood. -/
structure Chart (L : Edge) (μ : ℝ) (U : Set ℝ) (R : ℝ) where
  a : Vertex
  W : Vertex
  K : Edge
  pos : 0 < R
  regular : ∀ t ∈ U, ∀ y z : ℝ, |z| < R →
    AnalyticAt ℝ (vertexMap a) (y,z,t) ∧ AnalyticAt ℝ (vertexMap W) (y,z,t)
  zero : ∀ t ∈ U, ∀ y, a y 0 t = 0 ∧ W y 0 t = 0
  periodic : ∀ t ∈ U, ∀ z, Function.Periodic (fun y ↦ a y z t) (2*Real.pi) ∧
    Function.Periodic (fun y ↦ W y z t) (2*Real.pi)
  weight : ∀ t ∈ U, ∀ y d z, |d| < R → |z| < R →
    AnalyticAt ℝ (edgeMap K) (y,d,z,t) ∧ 0 < K y d z t ∧
    K (y+2*Real.pi) d z t = K y d z t
  identity : ∀ t ∈ U, ∀ y d z, |d| < R → |z| < R →
    transformed L a μ y d z t =
      W (y+t+d) (amp μ z d) t - W y z t - d^2 / 2 * K y d z t

def NormalForm (L : Edge) (μ : ℝ) (I : Set ℝ) :=
  ∀ t ∈ I, ∃ U ∈ 𝓝 t, ∃ R, Nonempty (Chart L μ U R)

def UniformVanishing (L : Edge) (μ : ℝ) (I : Set ℝ) :=
  ∀ J ⊆ I, IsCompact J → ∃ r > 0, ∀ t ∈ J, ∀ y : ℝ, ∀ p q : ℕ,
    0 < q → Nat.Coprime p q → (q : ℝ) * t = p * (2 * Real.pi) → Vanishes L μ q y t r

end

def step (p q : ℕ) : ℝ := ((2 : ℕ) : ℝ) * Real.pi * p / q

def PrimeTests (L : Edge) (μ : ℝ) (I : Set ℝ) (S : Set ℕ) (N : ℕ → ℕ) :=
  (∀ m, ∃ q ∈ S, q.Prime ∧ m ≤ q) ∧
  (∀ n, ∀ᶠ q in atTop, q ∈ S → q.Prime → n ≤ N q) ∧
  (∀ᶠ q in atTop, q ∈ S → q.Prime → ∀ p : ℕ, Nat.Coprime p q →
    step p q ∈ I → Through L μ q (step p q) (N q))

def Approached (L : Edge) (μ : ℝ) (I : Set ℝ) (t : ℝ) :=
  ∃ (p q m : ℕ → ℕ) (M : ℝ), Tendsto q atTop atTop ∧ Tendsto m atTop atTop ∧
    Tendsto (fun i ↦ step (p i) (q i)) atTop (𝓝 t) ∧
    (∀ i, 0 < q i ∧ Nat.Coprime (p i) (q i) ∧ step (p i) (q i) ∈ I ∧
      t < step (p i) (q i) ∧ (q i : ℝ) * (step (p i) (q i) - t) ≤ M) ∧
    ∀ᶠ i in atTop, Through L μ (q i) (step (p i) (q i)) (m i)

def SequenceTests (L : Edge) (μ : ℝ) (I : Set ℝ) :=
  ∀ p q : ℕ, 0 < q → Nat.Coprime p q → step p q ∈ I → Approached L μ I (step p q)

/-- A neighborhood of the phase circle, with the step allowed to vary locally. -/
def CircleDomain (L : Edge) (I : Set ℝ) :=
  ∀ t ∈ I, ∃ V ∈ 𝓝 t, ∃ R > 0, ∀ u ∈ V, ∀ d z : ℝ, |d| < R → |z| < R →
    Function.Periodic (fun y ↦ L y d z u) (((2 : ℕ) : ℝ)*Real.pi) ∧
    ∀ y : ℝ, AnalyticAt ℝ (edgeMap L) (y,d,z,u)

structure Data (L : Edge) (μ : ℝ) (I : Set ℝ) : Prop where
  exponent : μ ≠ 0
  interval : OrdConnected I
  nonempty : I.Nonempty
  openSet : IsOpen I
  inside : I ⊆ Ioo 0 Real.pi
  base : Admissible L I
  domain : CircleDomain L I

def Theorem11 : Prop :=
  ∀ (L : Edge) (μ : ℝ) (I : Set ℝ) (N : ℕ → ℕ), Data L μ I →
    PrimeTests L μ I univ N → NormalForm L μ I ∧ UniformVanishing L μ I

def SequenceCriterion : Prop :=
  ∀ (L : Edge) (μ : ℝ) (I : Set ℝ), Data L μ I → SequenceTests L μ I →
    NormalForm L μ I ∧ UniformVanishing L μ I

/-- Let the exponent be nonzero and the steps lie in a nonempty open interval in (0, π).
Assume the edge is analytic and periodic as in Data, with zero value, zero slope and
strictly negative second derivative in the excess at zero excess and amplitude.
At every sufficiently large prime denominator, test all reduced steps in the interval
to orders tending to infinity. Then local analytic charts exist, and on each compact
set of steps a common positive radius gives vanishing critical values at all rational steps. -/
theorem theorem11 : Theorem11 := by
  sorry

/-- Under the same edge hypotheses, suppose each reduced step is approached from above
by tested reduced steps. Both denominators and test orders tend to infinity, and
the denominator times the step gap stays bounded. Then both the local analytic charts
and the uniform vanishing conclusion of Theorem 1.1 hold. -/
theorem sequence_criterion : SequenceCriterion := by
  sorry

variable {L : Edge} {I : Set ℝ} {μ : ℝ}

/-- For the data of Theorem 1.1, take any unbounded selection of primes.
Assume all reduced steps in the interval at sufficiently large selected primes
pass the tests at orders tending to infinity along this selection. Both the
normal form and uniform vanishing on compact sets of steps follow. -/
theorem sparse_primes (h : Data L μ I) {S : Set ℕ} {N : ℕ → ℕ}
    (ht : PrimeTests L μ I S N) :
    NormalForm L μ I ∧ UniformVanishing L μ I := by
  sorry

/-- Assume the local analytic charts of NormalForm, with periodic change
and potential vanishing at zero amplitude and a positive periodic weight.
Then every finite test holds at each nonnegative reduced step in I. -/
theorem necessary {L : Edge} {μ : ℝ} {I : Set ℝ} (hn : NormalForm L μ I)
    (p q : ℕ) (hq : 0 < q) (hp : p.Coprime q) (ht : step p q ∈ I) (n : ℕ) :
    Through L μ q (step p q) n := by
  sorry

end PrimePeriod

/-! ## Formal periodic solutions -/

namespace PrimePeriod.Rigidity

open PowerSeries
open scoped Interval

/-- Formal displacement and reduced momentum are power series in the amplitude r.
For the positive stiffness in Proposition 2.1, the momentum for the
negated action is P = r z. -/
abbrev Series := PowerSeries ℝ

/-- For f analytic at zero and a displacement of zero constant term, this
evaluates the Taylor expansion by a finite sum at each order. -/
def jet (f : ℝ → ℝ) (u : Series) : Series :=
  PowerSeries.mk fun n => ∑ k ∈ Finset.range (n+1),
    iteratedDeriv k f 0 / (k.factorial : ℝ) * coeff n (u ^ k)

def invMass (A : ℝ → ℝ) (x v : ℝ) := (A (x+v))⁻¹
def drift (C : ℝ → ℝ) (μ x v : ℝ) := Real.exp (μ*v) * C (x+v)
def pot (B : ℝ → ℝ) (μ x v : ℝ) := Real.exp (((2 : ℕ) : ℝ)*μ*v) * B (x+v)
def quad (A : ℝ → ℝ) (x v : ℝ) := deriv A (x+v) / (((2 : ℕ) : ℝ) * A (x+v)^2)
def linear (C : ℝ → ℝ) (μ x v : ℝ) :=
  Real.exp (μ*v) * (deriv C (x+v) + μ*C (x+v))
def source (B : ℝ → ℝ) (μ x v : ℝ) :=
  Real.exp (((2 : ℕ) : ℝ)*μ*v) * (deriv B (x+v) + ((2 : ℕ) : ℝ)*μ*B (x+v)) / ((2 : ℕ) : ℝ)

def speed (A C : ℝ → ℝ) (μ x : ℝ) (u z : Series) :=
  jet (invMass A x) u * z + jet (drift C μ x) u

def force (A C B : ℝ → ℝ) (μ x : ℝ) (u z : Series) :=
  jet (quad A x) u * z^2 - jet (linear C μ x) u * z - jet (source B μ x) u

/-- Under the data and displacement conditions of Proposition 2.1 the velocity
equation gives twice the original Lagrangian divided by r² in this form. -/
def value (A B : ℝ → ℝ) (μ x : ℝ) (u z : Series) :=
  jet (pot B μ x) u - jet (invMass A x) u * z^2

/-- The Euler–Lagrange system u' = r speed, z' = r force. The displacement
has zero constant coefficient and is zero at both endpoints. -/
structure Shot (A C B : ℝ → ℝ) (T μ y : ℝ) where
  u : ℝ → Series
  z : ℝ → Series
  base : ∀ x, coeff 0 (u x) = 0
  left : u y = 0
  right : u (y+T) = 0
  du : ∀ n x, HasDerivAt (fun t => coeff n (u t))
    (coeff n (X * speed A C μ x (u x) (z x))) x
  dz : ∀ n x, HasDerivAt (fun t => coeff n (z t))
    (coeff n (X * force A C B μ x (u x) (z x))) x

/-- A single pair of periodic series for all orders. With the data of
Proposition 2.1 the integrals express coefficientwise zero action. -/
structure FormalLoop (A C B : ℝ → ℝ) (T μ y : ℝ) extends Shot A C B T μ y where
  perU : Function.Periodic u T
  perZ : Function.Periodic z T
  action : ∀ n, (∫ x in (0:ℝ)..T, coeff n (value A B μ x (u x) (z x))) = 0

def FormalHyp (A C B : ℝ → ℝ) (T μ : ℝ) : Prop :=
  Dense {y | Nonempty (FormalLoop A C B T μ y)}

structure Data (A C B : ℝ → ℝ) (T μ : ℝ) : Prop where
  period : 0 < T
  exponent : μ ≠ 0
  positive : ∀ x, 0 < A x
  regA : AnalyticOnNhd ℝ A Set.univ
  regC : AnalyticOnNhd ℝ C Set.univ
  regB : AnalyticOnNhd ℝ B Set.univ
  perA : Function.Periodic A T
  perC : Function.Periodic C T
  perB : Function.Periodic B T
  meanC : (∫ x in (0:ℝ)..T, C x) = 0
  meanB : (∫ x in (0:ℝ)..T, B x) = 0

def Proposition21 : Prop :=
  ∀ (A C B : ℝ → ℝ) (T μ : ℝ), Data A C B T μ → FormalHyp A C B T μ → C = 0 ∧ B = 0

/-- Assume a positive period, a nonzero exponent and analytic periodic A, C and B,
with A positive and C and B of mean zero. If a dense set of anchors admits formal
periodic solutions with zero action at every order, C and B vanish identically. -/
theorem proposition21 : Proposition21 := by
  sorry

end PrimePeriod.Rigidity

/-! ## Actions of periodic Lipschitz functions -/

namespace PrimePeriod.Crossing
open Filter Set MeasureTheory
open scoped Topology NNReal

/-- The action is tested on periodic Lipschitz functions. -/
def Loop (T : ℝ) (v : ℝ → ℝ) : Prop :=
  Function.Periodic v T ∧ ∃ K : ℝ≥0, LipschitzWith K v

def Y (v : ℝ → ℝ) (x : ℝ) := x + v x
def M (μ : ℝ) (v : ℝ → ℝ) (x : ℝ) := Real.exp (μ * v x)
def L (p m h D : ℝ) : ℝ := (p - m * h)^2 / ((2 : ℕ) : ℝ) + m * D
def density (μ : ℝ) (H D v : ℝ → ℝ) (x : ℝ) :=
  L (deriv (Y v) x) (M μ v x) (Real.sqrt (H (Y v x))) (D (Y v x))
def action (μ T : ℝ) (H D v : ℝ → ℝ) :=
  ∫ x in (0 : ℝ)..T, density μ H D v x

def LowerBound (μ T : ℝ) (H D : ℝ → ℝ) : Prop :=
  ∃ C : ℝ, ∀ v, Loop T v → C ≤ action μ T H D v

/-- Uniform divergence of the exponential weight on the period interval
with a common upper bound on the actions. -/
def HighSequence (μ T : ℝ) (H D : ℝ → ℝ) : Prop :=
  ∃ (v : ℕ → ℝ → ℝ) (C : ℝ), (∀ k, Loop T (v k)) ∧
    (∀ A : ℝ, ∀ᶠ k in atTop, ∀ x ∈ Icc 0 T, A ≤ M μ (v k) x) ∧
    ∀ k, action μ T H D (v k) ≤ C

def AtIndex (H : ℝ → ℝ) (a : ℝ) (d : ℕ) : Prop :=
  H a = 0 ∧ analyticOrderAt H a = ((2 * d : ℕ) : ℕ∞)

structure Profile (μ T : ℝ) (H : ℝ → ℝ) (N : ℕ) : Prop where
  mu_pos : 0 < μ
  period_pos : 0 < T
  analytic : ∀ a, AnalyticAt ℝ H a
  periodic : Function.Periodic H T
  nonneg : ∀ a, 0 ≤ H a
  nonzero : H ≠ 0
  attained : ∃ a, AtIndex H a N
  maximal : ∀ a, H a = 0 → analyticOrderAt H a ≤ ((2 * N : ℕ) : ℕ∞)
  large : 5 ≤ N

/-- Two analytic germs are allowed to differ at a corner. -/
structure Offset (T : ℝ) (H D : ℝ → ℝ) : Prop where
  continuous : Continuous D
  periodic : Function.Periodic D T
  away : ∀ a, H a ≠ 0 → AnalyticAt ℝ D a
  left : ∀ a, H a = 0 → ∃ f, AnalyticAt ℝ f a ∧ D =ᶠ[𝓝[≤] a] f
  right : ∀ a, H a = 0 → ∃ f, AnalyticAt ℝ f a ∧ D =ᶠ[𝓝[≥] a] f
  nonneg : ∀ a, H a = 0 → 0 ≤ D a

def Lemma31 : Prop :=
  ∀ (μ T : ℝ) (H D E : ℝ → ℝ) (N : ℕ), Profile μ T H N →
    Offset T H D → Offset T H E → (∀ a, H a = 0 → 0 < D a + E a) →
    ¬ ((LowerBound μ T H D ∧ HighSequence μ T H D) ∧
       (LowerBound μ T H E ∧ HighSequence μ T H E))

/-- Let μ and T be positive and let the nonzero, nonnegative analytic periodic H
have maximal zero order 2N with N ≥ 5. Assume the two continuous periodic offsets
are analytic away from the zeros, have one-sided analytic germs there, and are
nonnegative there with positive sum. The two actions cannot both be bounded below
and each have loops of bounded cost with exponential weights tending uniformly to infinity. -/
theorem lemma31 : Lemma31 := by
  sorry

end PrimePeriod.Crossing

/-! ## Primitives on closing cycles -/

namespace PrimePeriod.Primitive

open Finset Function Filter MeasureTheory
open scoped Topology

/-- Average of r terms starting at zero for r positive. At r = 0 this is zero. -/
def mean (r : ℕ) (u : ℕ → ℝ) : ℝ := (∑ j ∈ range r, u j) / r

/-- For positive length the block includes its starting site. Empty blocks give zero. -/
def block (r : ℕ) (a : ℤ → ℝ) (i : ℤ) : ℝ := mean r (fun j => a (i + j))

def cyclicMean (q : ℕ) (a : ℤ → ℝ) : ℝ := block q a 0

def sample (t y : ℝ) (f : ℝ → ℝ) (i : ℤ) : ℝ := f (y + i * t)

/-- For a reduced step s of positive denominator r this is the orbit average Π. -/
def project (r : ℕ) (s : ℝ) (f : ℝ → ℝ) (x : ℝ) : ℝ :=
  mean r (fun j => f (x + j * s))

def circleMean (f : ℝ → ℝ) : ℝ := (∫ x in 0..((2 : ℕ) : ℝ) * Real.pi, f x) / (((2 : ℕ) : ℝ) * Real.pi)

def forward (ν : ℝ) (a : ℤ → ℝ) (i : ℤ) : ℝ := (a (i + 1) - a i) / ν

def backward (ν : ℝ) (a : ℤ → ℝ) (i : ℤ) : ℝ := (a i - a (i - 1)) / ν

def Closes (q : ℕ) (t : ℝ) : Prop := ∃ p : ℤ, (q : ℝ) * t = p * (((2 : ℕ) : ℝ) * Real.pi)

variable {r : ℕ} {s : ℝ} {f : ℝ → ℝ} {K : ℝ}
variable {ι : Type*} {l : Filter ι} {Q : ι → ℕ} {t : ι → ℝ}
variable [l.NeBot]

/-- Along a nontrivial filter, closing steps eventually exceed a nonnegative reduced
step s of positive denominator r. The cycle lengths tend to infinity and length
times gap stays bounded. Eventually each list is periodic with its cycle length.
Divide forward or backward differences by the gap t n − s. Assume these quotients
approximate samples of a continuous 2π-periodic f with uniform error tending to zero.
Then f has mean zero and the centered lists converge uniformly to samples of the
mean-zero, 2π/r-periodic primitive of its orbit projection. -/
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
  sorry

end PrimePeriod.Primitive

/-! ## From finite stationary cycles to a formal stationary action -/

namespace PrimePeriod.Passage
open Filter Topology Finset

/-- A sequence of cycles. The anchor is site zero. We write the size as Q+1. -/
structure Grid where
  y : ℝ
  Q : ℕ → ℕ
  t : ℕ → ℝ
  t₀ : ℝ
  q₀ : ℕ
  hq : 0 < q₀

namespace Grid
variable (G : Grid)
abbrev Site (n : ℕ) := Fin (G.Q n + 1)
abbrev Row := (n : ℕ) → G.Site n → ℝ
def phase (n : ℕ) (i : G.Site n) := G.y + i.val * G.t n
def ν (n : ℕ) := G.t n - G.t₀
def T := ((2 : ℕ) : ℝ) * Real.pi / G.q₀

/-- Average q₀ equally spaced samples. For a reduced limiting step
of denominator q₀ these are the points of the rational orbit modulo 2π. -/
def proj (f : ℝ → ℝ) (x : ℝ) :=
  (∑ j ∈ range G.q₀, f (x + j * G.T)) / G.q₀

def mean (a : G.Row) (n : ℕ) :=
  (∑ i, a n i) / ((G.Q n + 1 : ℕ) : ℝ)

def fwd (a : G.Row) : G.Row := fun n i =>
  (a n (finRotate _ i) - a n i) / G.ν n

def bwd (a : G.Row) : G.Row := fun n i =>
  (a n i - a n ((finRotate _).symm i)) / G.ν n

end Grid

structure Regular (T : ℝ) (f : ℝ → ℝ) : Prop where
  an : ∀ x, AnalyticAt ℝ f x
  per : Function.Periodic f T

/-- Uniform o(1) on the varying finite cycles. -/
def Close (G : Grid) (a : G.Row) (f : ℝ → ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, ∀ i, |a n i - f (G.phase n i)| < ε

structure Matches (G : Grid) (a : G.Row) (f : ℝ → ℝ) : Prop where
  reg : Regular (2 * Real.pi) f
  close : Close G a f

/-! Each index h of a motion is the coefficient of r^(h+1).
The constant term is zero by construction. Edge indices start at zero. -/

abbrev Motion := ℕ → ℝ
abbrev Edge := ℕ → ℕ → ℕ → ℝ

abbrev Series := PowerSeries ℝ
abbrev cf (n : ℕ) := PowerSeries.coeff (R := ℝ) n
def series (u : Motion) : Series := PowerSeries.mk (Nat.casesOn · 0 u)

/-- Series in displacement or velocity with coefficients in ℝ[[r]]. -/
abbrev Bi := PowerSeries Series
abbrev col (j : ℕ) := PowerSeries.coeff (R := Series) j

/-- Substitution into a series with amplitude-series coefficients. Every
coefficient is a finite sum because the motion has zero constant term. -/
def plug (u : Motion) (A : Bi) : Series :=
  PowerSeries.mk fun n => ∑ j ∈ range (n+1), cf n (col j A * series u ^ j)

/-- Group a trivariate edge by powers of velocity. -/
def slice (A : Edge) (b : ℕ) : Bi :=
  PowerSeries.mk fun a => PowerSeries.mk fun c => A a b c

def raw (A : Edge) (u v : Motion) : Series :=
  plug v (PowerSeries.mk fun b => plug u (slice A b))

def Edge.mom (L : Edge) : Edge := fun a b c => -((b : ℝ)+1) * L a (b+1) c
def Edge.force (L : Edge) : Edge := fun a b c => -((a : ℝ)+1) * L (a+1) b c
def Edge.stiff (L : Edge) : ℝ := -((2 : ℕ) : ℝ) * L 0 2 0

abbrev Family (G : Grid) (α : Type) := (n : ℕ) → G.Site n → α

/-- Positive stiffness. At amplitude zero the constant and linear velocity
terms vanish at every displacement order. -/
def Edge.Base (L : Edge) : Prop :=
  0 < Edge.stiff L ∧ ∀ a b, b < 2 → L a b 0 = 0

/-- Scaled displacement and momentum, with coefficients indexed from degree one.
The forward difference divided by the step gap determines the velocity. -/
structure Finite (G : Grid) where
  L : Family G Edge
  u : Family G Motion
  p : Family G Motion
  N : ℕ → ℕ

variable {G : Grid}

namespace Finite
variable (J : Finite G)
def velocity : Family G Motion := fun n i h => G.fwd (fun m k => J.u m k h) n i

end Finite

/-- Components are indexed by *positive* powers starting at one. -/
def tangent (U : ℝ → Motion) (x : ℝ) := series fun h => deriv (fun y => U y h) x

/-- Full sequence convergence at every fixed order, including the
unprojected microscopic velocity. -/
structure Limits (J : Finite G) (U P V : ℝ → Motion) : Prop where
  displacement : ∀ h, Matches G (fun n i => J.u n i h) (fun x => U x h)
  momentum : ∀ h, Matches G (fun n i => J.p n i h) (fun x => P x h)
  velocity : ∀ h, Matches G (fun n i => J.velocity n i h) (fun x => V x h)

/-- Finite equations for the scaled variables through the tested degree.
The anchor condition is a limit for each fixed degree. -/
structure ScaledStationary {G : Grid} (J : Finite G) : Prop where
  base : ∀ n i, Edge.Base (J.L n i)
  tested : Tendsto J.N atTop atTop
  anchor : ∀ h, Tendsto (fun n => J.u n 0 h) atTop (𝓝 0)
  momentum : ∀ n h, h < J.N n → ∀ i,
    J.p n i h = cf (h+1) (raw (Edge.mom (J.L n i)) (J.u n i) (J.velocity n i))
  balance : ∀ n h, h < J.N n → ∀ i, G.bwd (fun m j => J.p m j h) n i =
    cf (h+1) (raw (Edge.force (J.L n i)) (J.u n i) (J.velocity n i))
  value : ∀ n h, h < J.N n → G.mean (fun m j =>
    cf (h+1) (raw (J.L m j) (J.u m j) (J.velocity m j))) n = 0

def tcoef (f : ℝ → ℝ) (n : ℕ) := iteratedDeriv n f 0 / (n.factorial : ℝ)

/-- Variables ordered as phase, excess, amplitude, step. -/
abbrev Lagrangian := ℝ → ℝ → ℝ → ℝ → ℝ

def divided (G : Grid) (L : Lagrangian) (β lam : ℝ) (n : ℕ) (x u v r : ℝ) :=
  L (x + u) (G.ν n * v) (G.ν n ^ β * r * Real.exp (lam * u)) (G.t n) / G.ν n ^ 2

def edgeJet (F : ℝ → ℝ → ℝ → ℝ) : Edge := fun a b c =>
  tcoef (fun u => tcoef (fun r => tcoef (fun v => F u v r) b) c) a

def scaledJets (G : Grid) (L : Lagrangian) (β lam : ℝ) : Family G Edge :=
  fun n i => edgeJet (divided G L β lam n (G.phase n i))

/-- The shift x ↦ x+u has not yet been made in these input functions. -/
structure Model where
  k : ℝ → ℝ
  b : ℝ → ℝ → ℝ → ℝ
  pot : ℝ → ℝ → ℝ → ℝ

def Model.integrand (m : Model) (x u v r : ℝ) :=
  -(1/((2 : ℕ) : ℝ)) * m.k (x+u) * (v - m.b (x+u) u r)^2 + m.pot (x+u) u r

def Model.averaged (m : Model) (G : Grid) : Model where
  k x := (G.proj (fun y => (m.k y)⁻¹) x)⁻¹
  b x u r := G.proj (fun y => m.b y u r) x
  pot x u r := G.proj (fun y => m.pot y u r) x

/-- For a reduced limiting step of denominator q₀ and positive stiffness,
the effective stiffness is the harmonic mean along the orbit. Drift and
potential use arithmetic means. -/
def effectiveIntegrand (G : Grid) (m : Model) := (m.averaged G).integrand

namespace Taylor
open PowerSeries

structure Smooth (f : ℝ → ℝ → ℝ) : Prop where
  inR : ∀ᶠ u in 𝓝 0, AnalyticAt ℝ (f u) 0
  inU : ∀ c, AnalyticAt ℝ (fun u => tcoef (f u) c) 0

end Taylor

namespace Model
open Taylor PowerSeries

variable (m : Model)

def K (x u : ℝ) := m.k (x+u)
def B (x u r : ℝ) := m.b (x+u) u r
def R (x u r : ℝ) := m.pot (x+u) u r

/-- Positive stiffness and regularity near zero of the shifted model data. -/
structure Hypotheses : Prop where
  positive : ∀ x, 0 < m.k x
  analytic : ∀ x, AnalyticAt ℝ (m.K x) 0
  drift : ∀ x, Smooth (m.B x)
  potential : ∀ x, Smooth (m.R x)
  drift_zero : ∀ x, ∀ᶠ u in 𝓝 0, m.B x u 0 = 0
  potential_zero : ∀ x, ∀ᶠ u in 𝓝 0, m.R x u 0 = 0

end Model

/-- For differentiable coefficient functions, the phase derivative
at each positive degree. -/
def velocity (U : ℝ → Motion) (x : ℝ) : Motion := fun h => deriv (fun y => U y h) x

abbrev Integrand := ℝ → ℝ → ℝ → ℝ → ℝ

/-- The formal equations and zero action use the coefficients of edgeJet.
The model hypotheses justify the derivatives for the effective integrand
in Lemma 4.2. Each action density coefficient is required to be regular. -/
structure FormalStationary (T y : ℝ) (F : Integrand) (U P : ℝ → Motion) : Prop where
  analytic : ∀ h, Regular T (fun x => U x h)
  anchored : ∀ h, U y h = 0
  mom_regular : ∀ h, Regular T (fun x => P x h)
  momentum : ∀ x, series (P x) = raw (Edge.mom (edgeJet (F x))) (U x) (velocity U x)
  euler : ∀ x, tangent P x = raw (Edge.force (edgeJet (F x))) (U x) (velocity U x)
  zero_action : ∀ n,
    Regular T (fun x => cf n (raw (edgeJet (F x)) (U x) (velocity U x))) ∧
    (∫ x in 0..T, cf n (raw (edgeJet (F x)) (U x) (velocity U x))) = 0

/-- The equations use Taylor coefficients of the divided edge with s=ν^β r.
Each fixed displacement coefficient at the anchor must tend to zero. -/
def Tested (G : Grid) (L : Lagrangian) (β lam : ℝ) (u p : Family G Motion)
    (N : ℕ → ℕ) : Prop :=
  ScaledStationary (G := G) ⟨scaledJets G L β lam, u, p, N⟩

/-- Uniform convergence in the phase (before restriction to the grid). -/
def UniformTaylorLimit (G : Grid) (L : Lagrangian) (β lam : ℝ) (m : Model) : Prop :=
  ∀ a b c, Regular (((2 : ℕ) : ℝ) * Real.pi) (fun x => edgeJet (m.integrand x) a b c) ∧
    ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, ∀ x,
      |edgeJet (divided G L β lam n x) a b c - edgeJet (m.integrand x) a b c| < ε

end PrimePeriod.Passage

namespace PrimePeriod.Primitive.Bridge

section
open Function Filter Finset
open scoped Topology Fin.CommRing ENNReal

/-- Require reduced rational steps approaching a reduced limiting step
from above. The varying denominators are Q n + 1 in the Passage convention. -/
structure ReducedSteps (G : Passage.Grid) : Prop where
  base : ∃ p : ℕ, p.Coprime G.q₀ ∧ G.t₀ = 2 * Real.pi * p / G.q₀
  large : Tendsto (fun n => G.Q n + 1) atTop atTop
  steps : ∀ᶠ n in atTop, G.t₀ < G.t n ∧ ∃ p : ℕ,
    p.Coprime (G.Q n + 1) ∧ G.t n = 2 * Real.pi * p / ((G.Q n + 1 : ℕ) : ℝ)
  bounded : ∃ K : ℝ, ∀ᶠ n in atTop, ((G.Q n + 1 : ℕ) : ℝ) * (G.t n - G.t₀) ≤ K

end

open PrimePeriod.Passage

/-- Assume nonnegative reduced steps approach a nonnegative reduced step from
above with denominators tending to infinity and bounded denominator times gap.
Require positive finite stiffness and zero constant and linear velocity terms
at zero amplitude, stationarity and zero values through orders tending to
infinity, and anchor coefficients tending to zero. Assume Model.Hypotheses
(positive stiffness, analytic stiffness germs, the indicated analytic drift
and potential germs vanishing at zero amplitude) and uniform convergence in
phase of every divided Taylor coefficient to its analytic 2π-periodic model
coefficient. Then displacement, momentum and velocity have uniform limits
at each order and the limiting series satisfies the effective stationary
equations and has zero action coefficient by coefficient. -/
theorem limit_action {G : Grid} {L : Lagrangian} {β lam : ℝ} {m : Model}
    {u p : Family G Motion} {N : ℕ → ℕ} (h : ReducedSteps G)
    (hj : Tested G L β lam u p N) (hm : m.Hypotheses)
    (hc : UniformTaylorLimit G L β lam m) :
    ∃ U P V, Limits (G := G) ⟨scaledJets G L β lam, u, p, N⟩ U P V ∧
      FormalStationary G.T G.y (effectiveIntegrand G m) U P := by
  sorry

end PrimePeriod.Primitive.Bridge

/-! ## Analytic solution of the rotation equation -/

namespace PrimePeriod.Division
open Real MeasureTheory Filter Set Metric
open scoped Topology

variable {S : Set ℝ} {f : ℝ → ℝ → ℝ}

/-- On an open set of steps in (0, π), let f be jointly analytic and periodic
in phase with period 2π. If every reduced rational rotation in the set has zero
cyclic mean at every phase, the rotation equation has a jointly analytic periodic
solution with zero phase mean. -/
theorem lemma4_3 (hS : IsOpen S) (hi : S ⊆ Ioo 0 π)
    (hp : ∀ t ∈ S, Function.Periodic (fun y => f y t) (2*π))
    (ha : ∀ t ∈ S, ∀ y, AnalyticAt ℝ (Function.uncurry f) (y,t))
    (hz : ∀ p q : ℕ, 0 < q → Nat.Coprime p q → 2*π*p/q ∈ S → ∀ y : ℝ,
      (1 / (q:ℝ)) * ∑ j ∈ Finset.range q, f (y + j * (2*π*p/q)) (2*π*p/q) = 0) :
    ∃ v : ℝ → ℝ → ℝ, (∀ t ∈ S, Function.Periodic (fun y => v y t) (2*π)) ∧
      (∀ t ∈ S, ∀ y, AnalyticAt ℝ (Function.uncurry v) (y,t)) ∧
      (∀ t ∈ S, (1 / (2*π)) * (∫ y in (0:ℝ)..2*π, v y t) = 0) ∧
      ∀ t ∈ S, ∀ y, v (y+t) t - v y t = f y t := by
  sorry

end PrimePeriod.Division

end

@[expose] public section
noncomputable section
namespace PrimePeriod
open Set Filter Topology

def delta (W : Vertex) (μ y d z t : ℝ) :=
  W (y+t+d) (amp μ z d) t - W y z t

def residual (L : Edge) (a W : Vertex) (μ : ℝ) : Edge :=
  fun y d z t ↦ transformed L a μ y d z t - delta W μ y d z t

namespace JetChanges
structure RegularAt (a : Vertex) (t : ℝ) : Prop where
  analytic : ∀ y, AnalyticAt ℝ (vertexMap a) (y,0,t)
  zero : ∀ y, a y 0 t = 0
  periodic : ∀ z, Function.Periodic (fun y => a y z t) (2 * Real.pi)
end JetChanges

namespace Stages
open JetChanges
structure Stage (L : Edge) (μ : ℝ) (I : Set ℝ) where
  a : Vertex
  W : Vertex
  change : ∀ t ∈ I, RegularAt a t
  potential : ∀ t ∈ I, RegularAt W t

variable {L : Edge} {I : Set ℝ} {μ : ℝ}
def Stage.edge (S : Stage L μ I) : Edge := residual L S.a S.W μ
end Stages

/-- At a step where the edge satisfies Admissible (joint analyticity,
local 2π-periodicity in phase and negative quadratic leading term at zero
amplitude), fix both endpoint displacements at zero. The anchored solution
and its value are jointly analytic in phase and amplitude near (y,0).
Every positive-radius anchored branch through zero agrees as a germ on the cycle.
The exponent and cycle length are arbitrary. No tests are required. -/
theorem anchored_branch {L : Edge} {I : Set ℝ} {t : ℝ} (h : Admissible L I)
    (ht : t ∈ I) (μ y : ℝ) (q : ℕ) :
    ∃ u : ℝ × ℝ → ℕ → ℝ,
      (∃ r > 0, Branch L μ q y t r (fun b => u (y,b))) ∧
      (∀ i, AnalyticAt ℝ (fun x => u x i) (y,0)) ∧
      AnalyticAt ℝ (fun x => action L μ q x.1 t x.2 (u x)) (y,0) ∧
      (∀ᶠ x in 𝓝 ((y,0) : ℝ × ℝ), Anchored L μ q x.1 t x.2 (u x)) ∧
      (∀ᶠ a in 𝓝 y, (∀ i, u (a,0) i = 0) ∧
        ∀ r > 0, ∀ v, Branch L μ q a t r v →
          ∀ᶠ b in 𝓝 (0 : ℝ), ∀ i ≤ q, u (a,b) i = v b i) := by
  sorry

/-- For the edge data of Theorem 1.1 under the general sequence tests at
reduced rational steps in the interval, every analytic periodic change and
endpoint subtraction vanishing at zero gives the finite stationary data of
Lemma 4.2. This applies at every starting phase and positive scaling exponent.
All steps lie in the interval with strictly positive gaps from the base step.
For any square model satisfying Model.Hypotheses and UniformTaylorLimit, it also gives
the anchored formal stationary loop with zero action. -/
theorem tested_application {L : Edge} {μ : ℝ} {I : Set ℝ} (h : Data L μ I)
    (hs : SequenceTests L μ I) (S : Stages.Stage L μ I)
    (p q : ℕ) (hq : 0 < q) (hc : p.Coprime q) (ht : step p q ∈ I)
    (y β : ℝ) (hβ : 0 < β) :
    ∃ G : Passage.Grid, G.t₀ = step p q ∧ G.q₀ = q ∧ G.y = y ∧
      Primitive.Bridge.ReducedSteps G ∧ (∀ n, G.t n ∈ I ∧ 0 < G.ν n) ∧
      ∃ (v w : Passage.Family G Passage.Motion) (N : ℕ → ℕ),
        Passage.Tested G S.edge β μ v w N ∧
        ∀ m : Passage.Model, m.Hypotheses → Passage.UniformTaylorLimit G S.edge β μ m →
          ∃ X P, Passage.FormalStationary G.T y (Passage.effectiveIntegrand G m) X P := by
  sorry

/-! ## Examples in the introduction -/

namespace FirstOrder

def edge : Edge := fun y d z _ ↦ -(d ^ 2 / ((2 : ℕ) : ℝ)) + z * Real.cos (3 * y)

/-- For the third cosine mode, the order-one tests hold at every reduced
step of prime denominator greater than three and for every exponent. -/
theorem prime_first_order (μ : ℝ) (q : ℕ) (_hq : q.Prime) (h : 3 < q) (p : ℕ)
    (hp : p.Coprime q) : Through edge μ q (step p q) 1 := by
  sorry

variable {μ y t r : ℝ} {p q : ℕ} {u : ℝ → ℕ → ℝ}

/-- On any analytic anchored branch through zero of positive radius at
the reduced step with numerator one and denominator three, the first
derivative of the critical value is three times the third cosine mode. -/
theorem derivative_step_three (hr : 0 < r) (hu : Branch edge μ 3 y (step 1 3) r u) :
    HasDerivAt (fun s ↦ action edge μ 3 y (step 1 3) s (u s))
      (3 * Real.cos (3 * y)) 0 := by
  sorry

end FirstOrder

namespace FixedOrder

def edge (m : ℕ) : Edge := fun _ d z _ => -(d^2 / ((2 : ℕ) : ℝ)) + z^(m+1)

variable {m p q : ℕ} {μ y t r : ℝ} {I : Set ℝ} {v : ℝ → ℕ → ℝ}

/-- For every natural order m, nonzero exponent and nonempty open interval
in (0,π), this edge satisfies the data and all tests through m but fails
both uniform vanishing and the normal form. -/
theorem counterexample (m : ℕ) (hμ : μ ≠ 0) (hc : OrdConnected I) (hn : I.Nonempty)
    (ho : IsOpen I) (hi : I ⊆ Ioo 0 Real.pi) :
    Data (edge m) μ I ∧ (∀ q t, Through (edge m) μ q t m) ∧
      (¬ UniformVanishing (edge m) μ I) ∧ ¬ NormalForm (edge m) μ I := by
  sorry

/-- On every analytic anchored branch through zero of positive radius,
the Taylor coefficient of degree m + 1 of the critical value equals q. -/
theorem leading_coefficient (hr : 0 < r) (hv : Branch (edge m) μ q y t r v) :
    iteratedDeriv (m+1) (fun s => action (edge m) μ q y t s (v s)) 0 /
      ((m+1).factorial : ℝ) = q := by
  sorry

end FixedOrder

namespace ZeroExponent

def edge : Edge := fun _ d z _ ↦ -(d ^ 2 / ((2 : ℕ) : ℝ)) + z * d

/-- With exponent zero, on every nonempty open set of steps in (0,π)
the anchored values for this edge vanish uniformly on compact sets, all
finite tests hold and the local analytic normal form fails. -/
theorem counterexample {I : Set ℝ} (hne : I.Nonempty) (ho : IsOpen I)
    (hi : I ⊆ Ioo 0 Real.pi) :
    Admissible edge I ∧ CircleDomain edge I ∧
      (∀ q t n, Through edge 0 q t n) ∧ UniformVanishing edge 0 I ∧
      ¬ NormalForm edge 0 I := by
  sorry

end ZeroExponent

end PrimePeriod
end
