-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import PrimePeriod.Action
public import PrimePeriod.Approach
@[expose] public section
noncomputable section
open Set Filter Topology
namespace PrimePeriod

def PrimeTests (L : Edge) (μ : ℝ) (I : Set ℝ) (S : Set ℕ) (N : ℕ → ℕ) :=
  (∀ m, ∃ q ∈ S, q.Prime ∧ m ≤ q) ∧
  (∀ n, ∀ᶠ q in atTop, q ∈ S → q.Prime → n ≤ N q) ∧
  (∀ᶠ q in atTop, q ∈ S → q.Prime → ∀ p : ℕ, Nat.Coprime p q →
    step p q ∈ I → Through L μ q (step p q) (N q))

def Approached (L : Edge) (μ : ℝ) (I : Set ℝ) (t : ℝ) :=
  ∃ (p q m : ℕ → ℕ) (M : ℝ), Tendsto q atTop atTop ∧ Tendsto m atTop atTop ∧
    Tendsto (fun i ↦ step (p i) (q i)) atTop (𝓝 t) ∧
    (∀ i, 0 < q i ∧ Nat.Coprime (p i) (q i) ∧ step (p i) (q i) ∈ I ∧
      t < step (p i) (q i) ∧ (q i : ℝ) * (step (p i) (q i) - t) ≤ M) ∧
    ∀ᶠ i in atTop, Through L μ (q i) (step (p i) (q i)) (m i)

def SequenceTests (L : Edge) (μ : ℝ) (I : Set ℝ) :=
  ∀ p q : ℕ, 0 < q → Nat.Coprime p q → step p q ∈ I → Approached L μ I (step p q)

theorem PrimeTests.approached {L : Edge} {μ : ℝ} {I : Set ℝ}
    {N : ℕ → ℕ} {S : Set ℕ} (h : PrimeTests L μ I S N)
    (ho : IsOpen I) (hi : I ⊆ Ioo 0 Real.pi) {t : ℝ} (ht : t ∈ I) :
    Approached L μ I t := by
  obtain ⟨p,q,hq,hlim,hall⟩ := prime_approach ho hi ht h.1
  refine ⟨p,q,N ∘ q,2*Real.pi,hq,?_,hlim,?_,?_⟩
  · refine tendsto_atTop.2 fun n ↦ ?_
    filter_upwards [hq.eventually (h.2.1 n)] with i hi'
    exact hi' (hall i).1 (hall i).2.1
  · intro i
    exact ⟨(hall i).2.1.pos, (hall i).2.2⟩
  · filter_upwards [hq.eventually h.2.2] with i hi'
    exact hi' (hall i).1 (hall i).2.1 _ (hall i).2.2.1 (hall i).2.2.2.1

theorem PrimeTests.sequence {L : Edge} {μ : ℝ} {I : Set ℝ}
    {N : ℕ → ℕ} {S : Set ℕ} (h : PrimeTests L μ I S N)
    (ho : IsOpen I) (hi : I ⊆ Ioo 0 Real.pi) : SequenceTests L μ I :=
  fun _ _ _ _ ht ↦ h.approached ho hi ht

/-- The shift used for the missing stationarity equation at the anchor. -/
theorem shift_action (L : Edge) (μ : ℝ) (q : ℕ) (y t s b : ℝ) (u : ℕ → ℝ) :
    action L μ q (y+b) t (amp μ s b) u = action L μ q y t s (fun i ↦ u i + b) := by
  apply Finset.sum_congr rfl
  intro i _
  simp only [phase, amp]
  rw [show y + b + i * t + u i = y + i * t + (u i + b) by ring,
    show u (i+1) + b - (u i + b) = u (i+1) - u i by ring,
    mul_add μ, Real.exp_add]
  ring_nf

end PrimePeriod
