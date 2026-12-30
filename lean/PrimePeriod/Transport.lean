-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import PrimePeriod.Crossing
public import PrimePeriod.TransportInput
@[expose] public section
noncomputable section
open Filter Set MeasureTheory Topology
namespace PrimePeriod.Crossing

/-- An integrand cut off below unit amplitude. The second component is its
logarithmic amplitude derivative. Only this derivative needs to be continuous. -/
structure Flux (T : ℝ) where
  val : ℝ → ℝ → ℝ
  logDeriv : ℝ → ℝ → ℝ
  periodic : ∀ y m, val (y+T) m = val y m
  cont : Continuous (fun p : ℝ × ℝ ↦ val p.1 (Real.exp p.2))
  smooth : Continuous (fun p : ℝ × ℝ ↦ logDeriv p.1 (Real.exp p.2))
  cut : ∀ y, val y 1 = 0
  deriv : ∀ y z, HasDerivAt (fun w ↦ val y (Real.exp w)) (logDeriv y (Real.exp z)) z

namespace Flux
variable {T μ : ℝ} (g : Flux T)

def field (μ x s : ℝ) := g.val s (Real.exp (μ * (s - x)))
def temporal (μ x s : ℝ) := -μ * g.logDeriv s (Real.exp (μ * (s - x)))

def primitive (μ : ℝ) (v : ℝ × ℝ) := ∫ s in v.1..v.2, g.field μ v.1 s

def pastIntegral (μ y m : ℝ) :=
  ∫ s in (y - Real.log m / μ)..y, μ * g.logDeriv s (m * Real.exp (μ*(s-y)))

theorem partial_x (μ x s : ℝ) :
    HasDerivAt (fun r ↦ g.field μ r s) (g.temporal μ x s) x := by
  have h : HasDerivAt (fun r ↦ μ * (s-r)) (-μ) x := by
    simpa using (((hasDerivAt_id' x).const_sub s).const_mul μ)
  have hh := (g.deriv s (μ*(s-x))).comp x h
  rw [mul_comm _ (-μ)] at hh
  exact hh

theorem shift (μ x y : ℝ) : g.primitive μ (x+T,y+T) = g.primitive μ (x,y) := by
  have he : (fun s ↦ g.field μ (x+T) (s+T)) = g.field μ x := by
    ext s
    unfold field
    rw [g.periodic, add_sub_add_right_eq_sub]
  change (∫ s in x+T..y+T, g.field μ (x+T) s) = ∫ s in x..y, g.field μ x s
  rw [← intervalIntegral.integral_comp_add_right, he]

theorem transfer (hFTC : MovingIntegralRule) (hμ : μ ≠ 0) :
    Transfer μ T g.val (g.pastIntegral μ) (g.primitive μ) := by
  have hf : Continuous (Function.uncurry (g.field μ)) := by
    exact g.cont.comp (f := fun p : ℝ × ℝ ↦ (p.2, μ * (p.2 - p.1))) (by fun_prop)
  have hh : Continuous (Function.uncurry (g.temporal μ)) := by
    exact continuous_const.mul (g.smooth.comp
      (f := fun p : ℝ × ℝ ↦ (p.2, μ * (p.2 - p.1))) (by fun_prop))
  have h := hFTC _ _ hf hh (g.partial_x μ) (by intro x; simp [field, g.cut])
  refine ⟨h.1,g.shift μ,?_⟩
  intro x y p
  have he : g.pastIntegral μ y (Real.exp (μ*(y-x))) =
      -(∫ s in x..y, g.temporal μ x s) := by
    unfold pastIntegral
    rw [Real.log_exp, mul_div_cancel_left₀ _ hμ, sub_sub_cancel,
      ← intervalIntegral.integral_neg]
    congr 1
    ext s
    unfold temporal
    rw [neg_mul,neg_neg,← Real.exp_add, show μ*(y-x) + μ*(s-y) = μ*(s-x) by ring]
  rw [he,sub_neg_eq_add]
  exact h.2 x y p

end Flux
end PrimePeriod.Crossing
