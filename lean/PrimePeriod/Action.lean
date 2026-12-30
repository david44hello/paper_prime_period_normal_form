-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Mathlib
@[expose] public section
noncomputable section
open Set Filter Topology Finset

namespace PrimePeriod

abbrev Edge := ℝ → ℝ → ℝ → ℝ → ℝ
abbrev Vertex := ℝ → ℝ → ℝ → ℝ

def phase (y t : ℝ) (i : ℕ) := y + i * t

def amp (μ s u : ℝ) := s * Real.exp (μ * u)

def action (L : Edge) (μ : ℝ) (q : ℕ) (y t s : ℝ) (u : ℕ → ℝ) : ℝ :=
  ∑ i ∈ range q, L (phase y t i + u i) (u (i+1) - u i) (amp μ s (u i)) t

/-- The values at indices zero and q describe the same vertex. -/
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

/-- The constant and linear coefficients in d at z = 0 vanish. The second derivative is -k. -/
def Admissible (L : Edge) (I : Set ℝ) : Prop :=
  ∀ t ∈ I, ∀ y : ℝ, AnalyticAt ℝ (edgeMap L) (y,0,0,t) ∧
    (∀ᶠ v : ℝ × ℝ in 𝓝 (0,0), L (y+2*Real.pi) v.1 v.2 t = L y v.1 v.2 t) ∧
    L y 0 0 t = 0 ∧ deriv (fun d ↦ L y d 0 t) 0 = 0 ∧
    iteratedDeriv 2 (fun d ↦ L y d 0 t) 0 < 0

def change (a : Vertex) (μ y t s b : ℝ) := b + a (y+b) (amp μ s b) t

def transformed (L : Edge) (a : Vertex) (μ y d z t : ℝ) :=
  L (y + a y z t) (d + a (y+t+d) (amp μ z d) t - a y z t)
    (amp μ z (a y z t)) t

/-- Local jointly analytic normal form on a product neighborhood. -/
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

end PrimePeriod
