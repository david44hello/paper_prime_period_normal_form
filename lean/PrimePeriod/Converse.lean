-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import PrimePeriod.Tests
@[expose] public section
noncomputable section
open Set Filter Topology Finset
namespace PrimePeriod

private theorem iteratedDeriv_zero_of_vanishes {f : ℝ → ℝ} {r : ℝ}
    (hf : ∀ s, |s| < r → f s = 0) (j : ℕ) :
    ∀ s : ℝ, |s| < r → iteratedDeriv j f s = 0 := by
  induction j with
  | zero =>
    intro s hs
    simpa only [iteratedDeriv_zero] using hf s hs
  | succ j ih =>
    intro s hs
    have hopen : IsOpen {x : ℝ | |x| < r} :=
      isOpen_lt continuous_abs continuous_const
    have hmem : {x : ℝ | |x| < r} ∈ 𝓝 s := hopen.mem_nhds hs
    have heq : iteratedDeriv j f =ᶠ[𝓝 s] (fun _ : ℝ ↦ (0 : ℝ)) := by
      filter_upwards [hmem] with x hx using ih x hx
    rw [iteratedDeriv_succ, heq.deriv_eq]
    simp

theorem all_tests_of_uniform {L : Edge} {μ : ℝ} {I : Set ℝ}
    (h : UniformVanishing L μ I) (p q : ℕ) (hq : 0 < q)
    (hp : p.Coprime q) (ht : step p q ∈ I) (n : ℕ) :
    Through L μ q (step p q) n := by
  obtain ⟨r, hr, hv⟩ :=
    h {step p q} (Set.singleton_subset_iff.mpr ht) isCompact_singleton
  have hstep : (q : ℝ) * step p q = p * (2 * Real.pi) := by
    have hq' : (q : ℝ) ≠ 0 := by positivity
    rw [step, Nat.cast_ofNat]
    field_simp
  intro y
  obtain ⟨u, hu, hz⟩ :=
    hv (step p q) (Set.mem_singleton _) y p q hq hp hstep
  refine ⟨r, hr, u, hu, ?_⟩
  intro j _
  exact iteratedDeriv_zero_of_vanishes
    (f := fun s ↦ action L μ q y (step p q) s (u s))
    hz j 0 (by simpa only [abs_zero] using hr)

end PrimePeriod
