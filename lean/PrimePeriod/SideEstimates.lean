-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import PrimePeriod.Flux
@[expose] public section
noncomputable section
open Set Real Filter Topology
namespace PrimePeriod.Crossing

def gamma (n d : ℕ) := (1-beta n/2) / d
def slack (n d j : ℕ) := 1-beta n-(j:ℝ)*gamma n d
def distanceScale (n d : ℕ) (s u : ℝ) := exp (gamma n d * u) * s

theorem sign_slack {n d j : ℕ} (hn : 4 ≤ n) (hd : 0 < d) :
    (slack n d j ≤ 0 ↔ 2*d*(n+1) ≤ j*(3*n+1)) ∧
    (slack n d j = 0 ↔ 2*d*(n+1) = j*(3*n+1)) := by
  have hn' : 0 < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hd' : 0 < (d : ℝ) := by exact_mod_cast hd
  have he : slack n d j = (2*d*(n+1:ℝ)-j*(3*n+1:ℝ))/(4*n*d) := by
    unfold slack gamma beta
    field_simp
    ring
  rw [he, div_le_iff₀ (by positivity), zero_mul, div_eq_zero_iff,
    or_iff_left (by positivity), sub_nonpos, sub_eq_zero]
  norm_cast

theorem beta_range {n : ℕ} (hn : 4 ≤ n) : 0 < beta n ∧ beta n < 1 := by
  refine ⟨beta_pos (by omega), ?_⟩
  have hn' : 4 ≤ (n:ℝ) := by exact_mod_cast hn
  unfold beta
  rw [div_lt_iff₀ (by positivity)]
  linarith

theorem gamma_match {n d : ℕ} (hn : 4 ≤ n) (hd : 4*d = 3*n+1) :
    gamma n d = 1 / (n:ℝ) := by
  have hn' : (4:ℝ) ≤ n := by exact_mod_cast hn
  have hd' : 0 < (d:ℝ) := by exact_mod_cast (by omega : 0 < d)
  have he : 4*(d:ℝ) = 3*n+1 := by exact_mod_cast hd
  unfold gamma beta
  field_simp
  linarith

theorem rescale_h {d : ℕ} (hd : 0 < d) (n : ℕ) (s u : ℝ) :
    (distanceScale n d s u)^d = exp ((1-beta n/2)*u) * s^d := by
  unfold distanceScale
  rw [mul_pow, ← exp_natCast_mul]
  congr 2
  unfold gamma
  have hd' : 0 < (d:ℝ) := by exact_mod_cast hd
  field_simp

theorem rescale_d (n d j : ℕ) (s u : ℝ) :
    exp (slack n d j * u) * (distanceScale n d s u)^j =
      exp ((1-beta n)*u) * s^j := by
  unfold distanceScale
  rw [mul_pow, ← exp_natCast_mul, ← mul_assoc, ← exp_add]
  congr 2
  unfold slack
  ring

/-- Pointwise Taylor bounds on a negative side, in terms of distance s to its zero. -/
structure LocalModel (d j : ℕ) (A c K s h D : ℝ) : Prop where
  pos : 0 < s
  small : s ≤ 1
  lower : s^d ≤ K * h
  depth : -D ≤ K * s^j
  first : -D ≤ (c + K*s)*s^j
  square : (A^2 - K*s)*s^(2*d) ≤ h^2

def Dominated (n : ℕ) (K h D : ℝ) :=
  ∀ u ≥ (0:ℝ), exp ((1-beta n)*u) * (-D) ≤ K * (1 + level (beta n) h u)

/-- This is the small-level part of the estimate, before the time integration. -/
def SmallCost (H D : ℝ → ℝ) (n : ℕ) (B K ε u y : ℝ) :=
  level (beta n) (sqrt (H y)) u ≤ B →
  let v := exp u * D y + exp u ^ 2 * sqrt (H y) ^ 2 / 2;
  (-ε) * exp (beta n*u) ≤ v ∨
    ∃ a d j A c t, Match H D n a d j A c ∧ 0 ≤ t ∧
      |y-a| ≤ K * exp (-(1/(n:ℝ))*u) ∧
      -gain d j A c t * exp (beta n*u) - K*exp ((beta n-1/(n:ℝ))*u) ≤ v

end PrimePeriod.Crossing
