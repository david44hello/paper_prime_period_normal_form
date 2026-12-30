-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Mathlib
public import PrimePeriod.Passage
public import PrimePeriod.ConvergeModes

@[expose] public section
noncomputable section

namespace PrimePeriod.Converge
open Set Metric Filter Topology
open scoped NNReal


/-! Interface with the centered displacement construction. A late enough
analytic representative is allowed at each order. No compatibility of the
representatives beyond that order, or uniform radius for them, is required. -/

open PrimePeriod.Passage (tcoef)

abbrev Stage := ℝ → ℝ → ℝ

def diffStage (A : Stage) (y t s : ℝ) := A (y+t) s - A y s
def stageP (L : Edge) (lam t : ℝ) (A : Stage) (y s : ℝ) :=
  momentumAt L lam y t s (A y s) (diffStage A y t s)
def stageG (L : Edge) (lam t : ℝ) (A : Stage) (y s : ℝ) :=
  forceAt L lam y t s (A y s) (diffStage A y t s)

structure Centered (L : Edge) (lam : ℝ) (I : Set ℝ) (u p : Rows) : Prop where
  disp : ∀ j, Division.Regular I (u j)
  mom : ∀ j, Division.Regular I (p j)
  disp_zero : ∀ t ∈ I, ∀ y, u 0 y t = 0
  mom_zero : ∀ t ∈ I, ∀ y, p 0 y t = 0
  mean : ∀ t ∈ I, ∀ j, (∫ y in (0:ℝ)..2*Real.pi, u j y t) = 0
  stages : ∀ t ∈ I, ∀ j : ℕ, ∃ A : Stage, ∀ y : ℝ,
    AnalyticAt ℝ (A y) 0 ∧
    (∀ i ≤ j, tcoef (A y) i = u i y t) ∧
    (∀ i ≤ j, tcoef (stageP L lam t A y) i = p i y t) ∧
    p j y t - p j (y-t) t = tcoef (stageG L lam t A y) j

/-- The concrete analytic output. The local neighborhood of steps is J. -/
structure Trajectory (L : Edge) (lam : ℝ) (J : Set ℝ) (R : ℝ)
    (u p : Rows) (a P : Vertex) : Prop where
  regular : ∀ t ∈ J, ∀ y z, |z| < R →
    AnalyticAt ℝ (vertexMap a) (y,z,t) ∧ AnalyticAt ℝ (vertexMap P) (y,z,t)
  periodic : ∀ t ∈ J, ∀ z : ℝ, Function.Periodic (fun y => a y z t) (2*Real.pi) ∧
    Function.Periodic (fun y => P y z t) (2*Real.pi)
  zero : ∀ t ∈ J, ∀ y : ℝ, a y 0 t = 0 ∧ P y 0 t = 0
  jets : ∀ t ∈ J, ∀ y : ℝ, ∀ j : ℕ,
    tcoef (fun s => a y s t) j = u j y t ∧ tcoef (fun s => P y s t) j = p j y t
  equations : ∀ t ∈ J, ∀ y z : ℝ, |z| < R →
    let d := a (y+t) z t - a y z t
    P y z t = momentumAt L lam y t z (a y z t) d ∧
    P y z t - P (y-t) z t = forceAt L lam y t z (a y z t) d

end PrimePeriod.Converge
