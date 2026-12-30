-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import PrimePeriod.CycleLimit
public import PrimePeriod.JetCentered
public import PrimePeriod.ConvergeBridge
public import PrimePeriod.RigidityProof
public import PrimePeriod.Limits
public import PrimePeriod.FirstOrder
public import PrimePeriod.FixedOrder
public import PrimePeriod.ZeroExponent
public import PrimePeriod.Applications
@[expose] public section
noncomputable section
open Set Filter Topology

namespace PrimePeriod
variable {L : Edge} {I : Set ℝ} {μ : ℝ}

/-- Convert a convergent stationary solution into a chart. The given Taylor
coefficients are those of the successive normalized finite changes. -/
theorem chart_from_ladder (h : Data L μ I) (D : Stages.Ladder L μ I h) :
    StationaryNormalisation L μ I := by
  intro t ht
  obtain ⟨J,R,a,P,hJ,htJ,hsub,hR,htraj⟩ :=
    Converge.centered_bridge h.base h.openSet h.domain ht (JetLadder.centered D)
  have hr : ∀ u ∈ J, JetChanges.RegularAt a u := by
    intro u hu
    exact ⟨fun y ↦ (htraj.regular u hu y 0 (by simpa using hR)).1,
      fun y ↦ (htraj.zero u hu y).1, fun z ↦ (htraj.periodic u hu z).1⟩
  have hjets : CyclicJets L a μ J := JetLadder.cyclic_jets D hsub hr
    (fun u hu i y ↦ (htraj.jets u hu y i).1)
  have hb : AnalyticBranch L a P μ J R := by
    refine ⟨hR,fun u hu y z hz ↦ (htraj.regular u hu y z hz).1,
      fun u hu z ↦ (htraj.periodic u hu z).1, fun u hu y ↦ (htraj.zero u hu y).1,
      ?_,hjets⟩
    intro u hu z hz y
    exact htraj.equations _ hu y z hz
  exact hb.to_change (hJ.mem_nhds htJ) h.openSet ht h.domain

/-- The more general sequence criterion immediately after Theorem 1.1. -/
theorem sequence_criterion : SequenceCriterion := by
  intro E lam J h hs
  obtain ⟨D⟩ := Stages.build_ladder h hs Rigidity.proposition21
  have hn := stationary_to_normal h (chart_from_ladder h D)
  exact ⟨hn, normal_implies_vanishing hn⟩

/-- Under the data hypotheses, test every indicated numerator for all large
selected primes with orders tending to infinity along an unbounded selection. -/
theorem sparse_primes (h : Data L μ I) {S : Set ℕ} {N : ℕ → ℕ}
    (ht : PrimeTests L μ I S N) :
    NormalForm L μ I ∧ UniformVanishing L μ I :=
  prime_and_sparse_of_sequence sequence_criterion h ht

/-- Theorem 1.1. Under the edge and interval hypotheses and growing-order
prime tests, the analytic normal form holds locally in the step. The
amplitude range for the anchored critical configurations and their vanishing
values is common to all rational steps on every compact subinterval. -/
theorem theorem11 : Theorem11 := theorem11_of_sequence sequence_criterion


end PrimePeriod
