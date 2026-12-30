-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import PrimePeriod.JetLadder
public import PrimePeriod.ConvergeCentered

@[expose] public section
noncomputable section
namespace PrimePeriod.JetLadder
open Stages
variable {L : Edge} {μ : ℝ} {I : Set ℝ} {h : Data L μ I}

/-- The exact real input required by the common-domain convergence argument. -/
theorem centered (D : Ladder L μ I h) : Converge.Centered L μ I (U D) (P D) :=
  ⟨U_regular D, P_regular D, fun _ ht => U_zero D ht, fun _ ht => P_zero D ht,
    fun _ ht => U_mean D ht, fun _ ht => stages D ht⟩

theorem exists_centered (h : Data L μ I) (hs : SequenceTests L μ I)
    (prop : Rigidity.Proposition21) :
    ∃ u p : Converge.Rows, Converge.Centered L μ I u p := by
  obtain ⟨D⟩ := build_ladder h hs prop
  exact ⟨U D,P D,centered D⟩


end PrimePeriod.JetLadder
