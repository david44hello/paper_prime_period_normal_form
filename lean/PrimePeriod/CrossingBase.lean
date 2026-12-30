-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Mathlib

@[expose] public section

noncomputable section
open Filter Set MeasureTheory
open scoped Topology NNReal
namespace PrimePeriod.Crossing

/-- A loop in the actual test class. -/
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

/-- Uniform divergence on a period is exactly divergence of the minimum. -/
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

def Strict (H D : ℝ → ℝ) (d : ℕ) : Prop := ∃ a, AtIndex H a d ∧ 0 < D a
def LargestStrict (H D : ℝ → ℝ) (n : ℕ) : Prop :=
  Strict H D n ∧ ∀ d, Strict H D d → d ≤ n

/-- The two claims of Section 3.1, kept separate from the loop hypotheses. -/
def Restrictions (H D : ℝ → ℝ) (n : ℕ) : Prop :=
  (∃ a d, AtIndex H a d ∧ D a = 0 ∧ 4*d = 3*n+1) ∧
  ∀ d, Strict H D d → n < 2*d → d < n → False

variable {μ T : ℝ} {H D E : ℝ → ℝ} {N n d : ℕ}

theorem Profile.index_le (h : Profile μ T H N) {a : ℝ} (ha : AtIndex H a d) : d ≤ N := by
  have hle := h.maximal a ha.1
  rw [ha.2] at hle
  have : 2*d ≤ 2*N := by exact_mod_cast hle
  omega

theorem Profile.exists_largest (h : Profile μ T H N) (hd : Strict H D d) :
    ∃ n, LargestStrict H D n ∧ d ≤ n ∧ n ≤ N := by
  classical
  have leN : ∀ j, Strict H D j → j ≤ N := by
    rintro j ⟨a, ha, _⟩
    exact h.index_le ha
  exact ⟨Nat.findGreatest (Strict H D) N,
    ⟨Nat.findGreatest_spec (leN d hd) hd, fun j hj => Nat.le_findGreatest (leN j hj) hj⟩,
    Nat.le_findGreatest (leN d hd) hd, Nat.findGreatest_le _⟩

def OneSign (H D : ℝ → ℝ) (N : ℕ) : Prop :=
  ∀ n, LargestStrict H D n → 3*N+1 ≤ 4*n → Restrictions H D n

theorem incompatible_of_top_strict (h : Profile μ T H N)
    (hs : ∀ a, H a = 0 → 0 < D a + E a) (hD : OneSign H D N) (hE : OneSign H E N)
    (ht : Strict H D N) : False := by
  have hN := h.large
  have top : LargestStrict H D N := by
    refine ⟨ht, ?_⟩
    rintro j ⟨a, ha, _⟩
    exact h.index_le ha
  obtain ⟨⟨a, i, ha, hz, hi⟩, hexcl⟩ := hD N top (by omega)
  have hEa : Strict H E i := ⟨a, ha, by simpa [hz] using hs a ha.1⟩
  obtain ⟨n, hn, hin, hnN⟩ := h.exists_largest hEa
  obtain ⟨b, j, hb, he, hj⟩ := (hE n hn (by omega)).1
  exact hexcl j ⟨b, hb, by simpa [he] using hs b hb.1⟩ (by omega) (by omega)

theorem incompatible (h : Profile μ T H N) (hs : ∀ a, H a = 0 → 0 < D a + E a)
    (hD : OneSign H D N) (hE : OneSign H E N) : False := by
  obtain ⟨a, ha⟩ := h.attained
  by_cases hd : 0 < D a
  · exact incompatible_of_top_strict h hs hD hE ⟨a, ha, hd⟩
  · exact incompatible_of_top_strict h (fun x hx => by rw [add_comm]; exact hs x hx)
      hE hD ⟨a, ha, by linarith [hs a ha.1]⟩

/-- Lemma 3.1 without any auxiliary estimate hypotheses. -/
def Lemma31 : Prop :=
  ∀ (μ T : ℝ) (H D E : ℝ → ℝ) (N : ℕ), Profile μ T H N →
    Offset T H D → Offset T H E → (∀ a, H a = 0 → 0 < D a + E a) →
    ¬ ((LowerBound μ T H D ∧ HighSequence μ T H D) ∧
       (LowerBound μ T H E ∧ HighSequence μ T H E))

end PrimePeriod.Crossing
end
