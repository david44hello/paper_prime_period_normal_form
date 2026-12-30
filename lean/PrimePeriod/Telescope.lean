-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import PrimePeriod.Action
@[expose] public section
noncomputable section
open Set Filter Topology Finset
namespace PrimePeriod

def chain (a : Vertex) (μ y t s : ℝ) (b : ℕ → ℝ) (i : ℕ) :=
  change a μ (phase y t i) t s (b i)

theorem chart_telescope {L : Edge} {μ R : ℝ} {U : Set ℝ} (C : Chart L μ U R)
    {p q : ℕ} {t : ℝ} (ht : t ∈ U) (hclose : (q : ℝ) * t = p * (2 * Real.pi))
    (y s : ℝ) (b : ℕ → ℝ) (hb : b q = b 0)
    (hsmall : ∀ i ∈ range q, |b (i+1) - b i| < R ∧ |amp μ s (b i)| < R) :
    action L μ q y t s (chain C.a μ y t s b) =
      -∑ i ∈ range q, (b (i+1) - b i)^2 / 2 *
        C.K (phase y t i + b i) (b (i+1) - b i) (amp μ s (b i)) t := by
  let potential (i : ℕ) :=
    C.W (phase y t i + b i) (amp μ s (b i)) t
  have hamp (u v : ℝ) : amp μ (amp μ s u) v = amp μ s (u + v) := by
    unfold amp
    rw [mul_add, Real.exp_add, mul_assoc]
  have hstep (i : ℕ) (hi : i ∈ range q) :
      L (phase y t i + chain C.a μ y t s b i)
        (chain C.a μ y t s b (i+1) - chain C.a μ y t s b i)
        (amp μ s (chain C.a μ y t s b i)) t =
      (potential (i+1) - potential i) -
        (b (i+1) - b i)^2 / 2 *
          C.K (phase y t i + b i) (b (i+1) - b i) (amp μ s (b i)) t := by
    have hphase :
        phase y t i + b i + t + (b (i+1) - b i) =
          phase y t (i+1) + b (i+1) := by
      unfold phase
      push_cast
      ring
    have hz :
        amp μ (amp μ s (b i)) (b (i+1) - b i) =
          amp μ s (b (i+1)) := by
      rw [hamp, show b i + (b (i+1) - b i) = b (i+1) by ring]
    have h := C.identity t ht (phase y t i + b i) (b (i+1) - b i)
      (amp μ s (b i)) (hsmall i hi).1 (hsmall i hi).2
    unfold transformed at h
    rw [hphase, hz, hamp] at h
    dsimp only [chain, change, potential]
    rw [← h]
    congr 1 <;> ring
  have hperiod : potential q = potential 0 := by
    dsimp only [potential, phase]
    rw [hb, hclose, Nat.cast_zero, zero_mul, add_zero,
      show y + (p : ℝ) * (2 * Real.pi) + b 0 =
        y + b 0 + (p : ℝ) * (2 * Real.pi) by ring]
    exact (C.periodic t ht (amp μ s (b 0))).2.nat_mul p (y + b 0)
  unfold action
  rw [Finset.sum_congr rfl hstep, Finset.sum_sub_distrib,
    Finset.sum_range_sub, hperiod, sub_self, zero_sub]

end PrimePeriod
