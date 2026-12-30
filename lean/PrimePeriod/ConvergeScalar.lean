-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Mathlib
public import PrimePeriod.Action
public import PrimePeriod.Implicit
public import PrimePeriod.ConvergeAxis

@[expose] public section
noncomputable section

namespace PrimePeriod.Converge
open Set Metric Filter Topology
open scoped NNReal


/-! Four real inputs, measured relative to a fixed real step a.
The names b,f,g below stand for 1/k, F and G respectively. -/

def cost (L : Edge) (lam y t s u d : ℝ) := L (y+u) d (s * Real.exp (lam*u)) t

def momentumAt (L : Edge) (lam y t s u d : ℝ) :=
  -deriv (cost L lam y t s u) d

def forceAt (L : Edge) (lam y t s u d : ℝ) :=
  -deriv (fun w => cost L lam y t s w d) u

def curvature (L : Edge) (y t : ℝ) := -iteratedDeriv 2 (fun d => L y d 0 t) 0

/-- Scalar implicit inverse of momentum, with its linear term separated. -/
structure ScalarChart (L : Edge) (lam a : ℝ) (b f g : Scalar) : Prop where
  inv : PeriodicGerm b
  fst : PeriodicGerm f
  snd : PeriodicGerm g
  flat : ∀ᶠ d in 𝓝 (0 : ℝ), ScalarFlat f d ∧ ScalarFlat g d
  pos : ∀ y, 0 < b (y,0)
  law : ∀ᶠ x : Vars in 𝓝 0, ∀ y : ℝ,
    let t := a + x 0
    let β := b (y,coords (x 0) 0 0 0)
    let d := β * x 3 + f (y,x)
    curvature L y t * β = 1 ∧
      x 3 = momentumAt L lam y t (x 1) (x 2) d ∧
      g (y,x) = forceAt L lam y t (x 1) (x 2) d

lemma coords_zero : coords 0 0 0 0 = 0 := by
  funext i
  fin_cases i <;> simp [coords]

lemma coords_eta (x : Vars) : coords (x 0) (x 1) (x 2) (x 3) = x := by
  funext i
  fin_cases i <;> rfl

end PrimePeriod.Converge
