-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import PrimePeriod.JetTransport

@[expose] public section

/-!
# Conservation of periodic jet tests under analytic changes (§4.1)

* `Admits` records a specified analytic anchor and a periodic configuration
  satisfying the value and all cyclic stationarity jets at each phase.
* `of_full` initializes it at the zero anchor from `AnchorJets.FullTests`.
* `Admits.residual` transports it, including the analytic dependence of the
  anchor on the step. It applies again to the new data.
* `full_residual`, `approached_residual` and `prime_residual` give direct
  applications. The new anchor is independent of the period and jet order.
-/

noncomputable section
namespace PrimePeriod.JetChanges
open Filter Topology Set AnchorJets

variable {a W : Vertex} {L : Edge} {μ y t r : ℝ} {p q m n : ℕ}
    {u v : ℝ → ℕ → ℝ} {b : Anchor} {I : Set ℝ}

/-- The analytic anchor is common to all phases. Witnesses need only
be analytic in amplitude and may otherwise be chosen independently. -/
structure Admits (L : Edge) (μ : ℝ) (q : ℕ) (t : ℝ) (n : ℕ) (b : Anchor) : Prop where
  anchor : AnchorAt b t
  tests : ∀ y, ∃ u, Row q (b y t) u ∧ StationaryJets L μ q y t u n

theorem Admits.mono (h : Admits L μ q t n b) (hm : m ≤ n) : Admits L μ q t m b := by
  refine ⟨h.anchor, fun z => ?_⟩
  obtain ⟨u, hu, hs⟩ := h.tests z
  exact ⟨u, hu, hs.mono hm⟩

/-- Changes need not be small in norm. Only their behavior at zero enters.
No hypotheses on the original edge or restrictions on the tested order
are needed once the configurations have been supplied. -/
theorem Admits.residual (h : Admits L μ q t n b) (hc : (q : ℝ) * t = p * (2 * Real.pi))
    (ha : RegularAt a t) (hW : RegularAt W t) :
    Admits (PrimePeriod.residual L a W μ) μ q t n (pullAnchor a μ b) := by
  refine ⟨h.anchor.pull ha μ, fun z => ?_⟩
  obtain ⟨u, hu, hs⟩ := h.tests z
  exact ⟨pullRow a μ z t u, hu.pull hc ha μ z, pull_jets hu hc ha hW hs⟩

theorem Admits.at_step (h : Admits L μ q (step p q) n b) (hq : 0 < q)
    (ha : RegularAt a (step p q)) (hW : RegularAt W (step p q)) :
    Admits (PrimePeriod.residual L a W μ) μ q (step p q) n (pullAnchor a μ b) :=
  h.residual (close_step p hq) ha hW

/-! ## Passing from the original anchored tests to genuine periodic rows -/

theorem vary_congr {u v : ℕ → ℝ} (he : ∀ j ≤ q, u j = v j) (s : ℝ) (i : ℕ) :
    (fun w => action L μ q y t s (vary q u i w)) =
      fun w => action L μ q y t s (vary q v i w) := by
  funext w
  apply action_congr
  intro j hj
  by_cases hi : i = 0
  · simp only [vary, hi, ite_true, moveAnchor, he j hj]
  · by_cases h : j = i
    · simp [vary, hi, h]
    · simp [vary, hi, Function.update_of_ne h, he j hj]

theorem jets_congr (hs : StationaryJets L μ q y t u n)
    (he : ∀ᶠ s in 𝓝 (0 : ℝ), ∀ i ≤ q, u s i = v s i) :
    StationaryJets L μ q y t v n := by
  have hv : (fun s => action L μ q y t s (u s)) =ᶠ[𝓝 0] fun s => action L μ q y t s (v s) :=
    he.mono fun _ h => action_congr h
  have hp (i : ℕ) (hi : i < q) :
      (fun s => partialAt L μ q y t s (u s) i) =ᶠ[𝓝 0]
        fun s => partialAt L μ q y t s (v s) i := by
    filter_upwards [he] with s h
    unfold partialAt
    rw [vary_congr (L := L) (μ := μ) (y := y) (t := t) h s i, h i hi.le]
  refine ⟨hs.value_analytic.congr hv, fun i hi => (hs.partial_analytic i hi).congr (hp i hi),
    ?_, fun j hj => (hv.iteratedDeriv_eq j).symm.trans (hs.value_zero j hj),
    fun i hi j hj => ((hp i hi).iteratedDeriv_eq j).symm.trans (hs.partial_zero i hi j hj)⟩
  filter_upwards [he, hs.genuine] with s h hg
  intro i hi
  unfold partialAt
  rw [← vary_congr (L := L) (μ := μ) (y := y) (t := t) h s i, ← h i hi.le]
  exact hg i hi

def periodize (q : ℕ) (u : ℝ → ℕ → ℝ) (s : ℝ) (i : ℕ) :=
  if i % q = 0 then 0 else u s (i % q)

theorem periodize_row (hr : 0 < r) (hu : Branch L μ q y t r u) :
    Row q (fun _ => 0) (periodize q u) := by
  constructor
  · intro i
    simp [periodize, hu.1]
  · intro i
    by_cases h : i % q = 0
    · simp only [periodize, ite_eq_left h]
      exact analyticAt_const
    · simp only [periodize, ite_eq_right h]
      exact hu.2.1 _ _ ⟨neg_lt_zero.mpr hr, hr⟩
  · intro s i
    simp [periodize, Nat.add_mod_right]
  · intro s
    simp [periodize]

theorem periodize_eq (hr : 0 < r) (hu : Branch L μ q y t r u) :
    ∀ᶠ s in 𝓝 (0 : ℝ), ∀ i ≤ q, u s i = periodize q u s i := by
  filter_upwards [Ioo_mem_nhds (neg_lt_zero.mpr hr) hr] with s h
  have hd := hu.2.2 s (abs_lt.mpr h)
  intro i hi
  rcases hi.eq_or_lt with he | hl
  · simp [periodize, he, hd.2.1]
  · rw [periodize, Nat.mod_eq_of_lt hl]
    split
    · next h0 => rw [h0, hd.1]
    · rfl

theorem of_full (h : FullTests L μ q t n) : Admits L μ q t n 0 := by
  refine ⟨anchorAt_zero t, fun z => ?_⟩
  obtain ⟨r,hr,u,hu,hs⟩ := h z
  exact ⟨periodize q u, periodize_row hr hu, jets_congr hs (periodize_eq hr hu)⟩

theorem of_through (hL : Admissible L I) (ht : t ∈ I) (h : Through L μ q t n) :
    Admits L μ q t n 0 :=
  of_full (through_full hL ht h)

theorem full_residual (h : FullTests L μ q t n) (hc : (q : ℝ) * t = p * (2 * Real.pi))
    (ha : RegularAt a t) (hW : RegularAt W t) :
    Admits (residual L a W μ) μ q t n (pullAnchor a μ 0) :=
  (of_full h).residual hc ha hW

/-- Directly from an approximating sequence, without changing the
sequence or the tested orders. The change may be local around the limit. -/
theorem approached_residual (hL : Admissible L I) (h : Approached L μ I t)
    (ha : ∀ᶠ x in 𝓝 t, RegularAt a x) (hW : ∀ᶠ x in 𝓝 t, RegularAt W x) :
    ∃ (p q m : ℕ → ℕ) (M : ℝ), Tendsto q atTop atTop ∧ Tendsto m atTop atTop ∧
      Tendsto (fun i => step (p i) (q i)) atTop (𝓝 t) ∧
      (∀ i, 0 < q i ∧ Nat.Coprime (p i) (q i) ∧ step (p i) (q i) ∈ I ∧
        t < step (p i) (q i) ∧ (q i : ℝ) * (step (p i) (q i) - t) ≤ M) ∧
      AnchorAt (pullAnchor a μ 0) t ∧
      (∀ᶠ i in atTop, Admits (residual L a W μ) μ (q i) (step (p i) (q i)) (m i)
        (pullAnchor a μ 0)) ∧
      ∀ k, ∀ᶠ i in atTop, Admits (residual L a W μ) μ (q i) (step (p i) (q i)) k
        (pullAnchor a μ 0) := by
  obtain ⟨p,q,m,M,hq,hm,ht,hall,hs,_⟩ := approached_full hL h
  have hj : ∀ᶠ i in atTop, Admits (residual L a W μ) μ (q i) (step (p i) (q i)) (m i)
      (pullAnchor a μ 0) := by
    filter_upwards [hs, ht.eventually ha, ht.eventually hW] with i hi hi' hw
    exact (of_full hi).at_step (hall i).1 hi' hw
  refine ⟨p,q,m,M,hq,hm,ht,hall,(anchorAt_zero t).pull ha.self_of_nhds μ,hj,fun k => ?_⟩
  filter_upwards [hj, hm.eventually (eventually_ge_atTop k)] with i hi hk
  exact hi.mono hk

theorem prime_residual {S : Set ℕ} {N : ℕ → ℕ} (hL : Admissible L I)
    (h : PrimeTests L μ I S N) (ha : ∀ x ∈ I, RegularAt a x)
    (hW : ∀ x ∈ I, RegularAt W x) (k : ℕ) :
    ∀ᶠ q in atTop, q ∈ S → q.Prime → ∀ p : ℕ, p.Coprime q → step p q ∈ I →
      Admits (residual L a W μ) μ q (step p q) (N q) (pullAnchor a μ 0) ∧
      Admits (residual L a W μ) μ q (step p q) k (pullAnchor a μ 0) := by
  filter_upwards [prime_full hL h k] with q hq
  intro hmem hp p hcop ht
  obtain ⟨hN,hk⟩ := hq hmem hp p hcop ht
  exact ⟨(of_full hN).at_step hp.pos (ha _ ht) (hW _ ht),
    (of_full hk).at_step hp.pos (ha _ ht) (hW _ ht)⟩

end PrimePeriod.JetChanges
