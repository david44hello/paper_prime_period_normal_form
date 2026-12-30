-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Mathlib
public import PrimePeriod.Action
public import PrimePeriod.Uniform
public import PrimePeriod.Cylinder
@[expose] public section
noncomputable section
open Set Filter Topology Finset
namespace PrimePeriod

def pull (a f : Vertex) (μ : ℝ) : Vertex :=
  fun y z t ↦ f (y + a y z t) (amp μ z (a y z t)) t

private lemma amp_comp (μ z d e : ℝ) :
    amp μ (amp μ z d) e = amp μ z (d + e) := by
  unfold amp
  rw [mul_add, Real.exp_add, mul_assoc]

theorem compose_change (L : Edge) (μ : ℝ) (a W b V : Vertex) :
    residual (residual L a W μ) b V μ =
      residual L (b + pull b a μ) (pull b W μ + V) μ := by
  funext y d z t
  have hphase (x c : ℝ) :
      y + x + t + (d + c - x) = y + t + d + c := by
    ring
  have hamp (x c : ℝ) :
      x + (d + c - x) = d + c := by
    ring
  have hdiff (x c u v : ℝ) :
      d + c - x + v - u = d + (c + v) - (x + u) := by
    ring
  simp only [residual, transformed, delta, Pi.add_apply, pull, amp_comp,
    hphase, hamp, hdiff]
  rw [add_assoc y (b y z t)]
  ring

end PrimePeriod
