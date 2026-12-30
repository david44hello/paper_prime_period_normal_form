-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import PrimePeriod.Converse
public import PrimePeriod.Vanishing
public import PrimePeriod.Transverse
public import PrimePeriod.Witness
@[expose] public section
noncomputable section
open Set Filter Topology

namespace PrimePeriod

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

/-- Theorem 1.1, with all primes. -/
def Theorem11 : Prop :=
  ∀ (L : Edge) (μ : ℝ) (I : Set ℝ) (N : ℕ → ℕ), Data L μ I →
    PrimeTests L μ I univ N → NormalForm L μ I ∧ UniformVanishing L μ I

/-- The general sequence criterion in the paragraph following Theorem 1.1. -/
def SequenceCriterion : Prop :=
  ∀ (L : Edge) (μ : ℝ) (I : Set ℝ), Data L μ I → SequenceTests L μ I →
    NormalForm L μ I ∧ UniformVanishing L μ I

theorem prime_and_sparse_of_sequence (hs : SequenceCriterion)
    {L : Edge} {μ : ℝ} {I : Set ℝ} (hd : Data L μ I)
    {N : ℕ → ℕ} {S : Set ℕ} (ht : PrimeTests L μ I S N) :
    NormalForm L μ I ∧ UniformVanishing L μ I := by
  exact hs L μ I hd (ht.sequence hd.openSet hd.inside)

theorem theorem11_of_sequence (hs : SequenceCriterion) : Theorem11 :=
  fun _ _ _ _ hd ht ↦ prime_and_sparse_of_sequence hs hd ht

theorem necessary {L : Edge} {μ : ℝ} {I : Set ℝ} (hn : NormalForm L μ I)
    (p q : ℕ) (hq : 0 < q) (hp : p.Coprime q) (ht : step p q ∈ I) (n : ℕ) :
    Through L μ q (step p q) n :=
  all_tests_of_uniform (normal_implies_vanishing hn) p q hq hp ht n

theorem example_data {μ : ℝ} (hμ : μ ≠ 0) :
    Data (exampleEdge μ) μ (Ioo 0 Real.pi) := by
  refine ⟨hμ, inferInstance, nonempty_Ioo.mpr Real.pi_pos, isOpen_Ioo, Subset.rfl,
    example_admissible _ _, ?_⟩
  exact fun _ _ ↦ ⟨univ, univ_mem, 1, zero_lt_one, fun _ _ _ _ _ _ ↦
    ⟨fun _ ↦ rfl, fun _ ↦ example_edge_analytic _ _⟩⟩

theorem example_tests (μ : ℝ) :
    PrimeTests (exampleEdge μ) μ (Ioo 0 Real.pi) univ id := by
  refine ⟨?_,?_,?_⟩
  · intro m
    obtain ⟨q,hle,hq⟩ := Nat.exists_infinite_primes m
    exact ⟨q,mem_univ _,hq,hle⟩
  · intro n
    filter_upwards [eventually_ge_atTop n] with _ hn _ _
    exact hn
  · exact Eventually.of_forall fun q _ hq p hp ht ↦
      necessary (example_chart μ _) p q hq.pos hp ht _

/-- The perturbation genuinely depends on the amplitude for a nonzero exponent. -/
theorem example_not_constant {μ d : ℝ} (hμ : μ ≠ 0) (hd : d ≠ 0) (y t : ℝ) :
    exampleEdge μ y d 1 t ≠ exampleEdge μ y d 0 t := by
  have he : Real.exp (μ * d) ≠ 1 := by
    intro h
    exact mul_ne_zero hμ hd (Real.exp_injective (h.trans Real.exp_zero.symm))
  simp only [exampleEdge,amp,one_mul,zero_mul]
  intro h
  exact he (by linarith)


end PrimePeriod
