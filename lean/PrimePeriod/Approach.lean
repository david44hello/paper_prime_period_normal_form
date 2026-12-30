-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Mathlib
@[expose] public section
noncomputable section
open Set Filter Topology Finset
namespace PrimePeriod

def step (p q : ℕ) : ℝ := ((2 : ℕ) : ℝ) * Real.pi * p / q

/-- Strict prime approximants, including an arbitrary unbounded set of allowed primes. -/
theorem prime_approach {I : Set ℝ} (hI : IsOpen I) (hi : I ⊆ Ioo 0 Real.pi)
    {t : ℝ} (ht : t ∈ I) {S : Set ℕ}
    (hS : ∀ m : ℕ, ∃ q ∈ S, q.Prime ∧ m ≤ q) :
    ∃ p q : ℕ → ℕ, Tendsto q atTop atTop ∧
      Tendsto (fun i ↦ step (p i) (q i)) atTop (𝓝 t) ∧
      ∀ i, q i ∈ S ∧ (q i).Prime ∧ Nat.Coprime (p i) (q i) ∧
        step (p i) (q i) ∈ I ∧ t < step (p i) (q i) ∧
        (q i : ℝ) * (step (p i) (q i) - t) ≤ 2 * Real.pi := by
  obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.mp hI t ht
  have ht0 : 0 < t := (hi ht).1
  have hπ : 0 < 2 * Real.pi := by positivity
  obtain ⟨N, hN⟩ := exists_nat_gt (2 * Real.pi / δ)
  choose q hq using fun i : ℕ ↦ hS (max (i + 1) N)
  have hqpos (i : ℕ) : 0 < (q i : ℝ) := by
    exact_mod_cast (hq i).2.1.pos
  have hqtop : Tendsto q atTop atTop := by
    refine tendsto_atTop.2 fun b ↦ ?_
    filter_upwards [eventually_ge_atTop b] with i hib
    have hle : i + 1 ≤ q i := (le_max_left _ _).trans (hq i).2.2
    exact hib.trans ((Nat.le_succ i).trans hle)
  let p : ℕ → ℕ := fun i ↦ ⌊(q i : ℝ) * t / (2 * Real.pi)⌋₊ + 1
  have herr (i : ℕ) :
      t < step (p i) (q i) ∧
      (q i : ℝ) * (step (p i) (q i) - t) ≤ 2 * Real.pi := by
    have hqi := hqpos i
    have hnonneg : 0 ≤ (q i : ℝ) * t / (2 * Real.pi) := by
      positivity
    have hlo := (le_div_iff₀ hπ).mp (Nat.floor_le hnonneg)
    have hhi := (div_lt_iff₀ hπ).mp
      (Nat.lt_floor_add_one ((q i : ℝ) * t / (2 * Real.pi)))
    constructor
    · unfold step
      apply (lt_div_iff₀ hqi).mpr
      simp only [p, Nat.cast_add, Nat.cast_one]
      linarith only [hhi]
    · have hm : (q i : ℝ) * step (p i) (q i) =
          2 * Real.pi * (p i : ℝ) := by
        rw [step, Nat.cast_ofNat, mul_comm (q i : ℝ), div_mul_cancel₀ _ hqi.ne']
      rw [mul_sub, hm]
      simp only [p, Nat.cast_add, Nat.cast_one]
      linarith only [hlo]
  have hdist (i : ℕ) {ε : ℝ} (hε : 0 < ε)
      (hlarge : 2 * Real.pi / ε < (q i : ℝ)) :
      dist (step (p i) (q i)) t < ε := by
    rw [Real.dist_eq, abs_of_pos (sub_pos.mpr (herr i).1)]
    have hlt := (div_lt_iff₀ hε).mp hlarge
    apply lt_of_not_ge
    intro h
    exact (not_le_of_gt hlt)
      ((mul_le_mul_of_nonneg_left h (hqpos i).le).trans (herr i).2)
  refine ⟨p, q, hqtop, ?_, ?_⟩
  · apply Metric.tendsto_nhds.mpr
    intro ε hε
    obtain ⟨M, hM⟩ := exists_nat_gt (2 * Real.pi / ε)
    filter_upwards [hqtop.eventually (eventually_ge_atTop M)] with i hiM
    have hMi : M ≤ q i := hiM
    exact hdist i hε (hM.trans_le (by exact_mod_cast hMi))
  · intro i
    have hNi : N ≤ q i := (le_max_right _ _).trans (hq i).2.2
    have hmem : step (p i) (q i) ∈ I := by
      apply hball
      apply Metric.mem_ball.mpr
      exact hdist i hδ (hN.trans_le (by exact_mod_cast hNi))
    refine ⟨(hq i).1, (hq i).2.1, ?_, hmem, (herr i).1, (herr i).2⟩
    have hpq : p i < q i := by
      have hstep : step (p i) (q i) < Real.pi := (hi hmem).2
      rw [step, Nat.cast_ofNat] at hstep
      have hprod := (div_lt_iff₀ (hqpos i)).mp hstep
      have hreal : (p i : ℝ) < (q i : ℝ) := by
        apply lt_of_not_ge
        intro h
        have hle := mul_le_mul_of_nonneg_left h Real.pi_pos.le
        linarith only [hprod, hle, mul_pos Real.pi_pos (hqpos i)]
      exact_mod_cast hreal
    have hp : 0 < p i := Nat.succ_pos _
    apply Nat.Coprime.symm
    apply ((hq i).2.1.coprime_iff_not_dvd).mpr
    intro hd
    exact (not_le_of_gt hpq) (Nat.le_of_dvd hp hd)

end PrimePeriod
