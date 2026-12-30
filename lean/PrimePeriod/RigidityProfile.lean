-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Mathlib
public import PrimePeriod.RigidityOrders

@[expose] public section

noncomputable section
namespace PrimePeriod.Rigidity

open Filter Set PrimePeriod.Crossing
open scoped Topology

variable {μ T : ℝ} {H D : ℝ → ℝ} {N : ℕ}

structure Shape (μ T : ℝ) (H : ℝ → ℝ) : Prop where
  mu_pos : 0 < μ
  period_pos : 0 < T
  analytic : ∀ x, AnalyticAt ℝ H x
  periodic : Function.Periodic H T
  nonneg : ∀ x, 0 ≤ H x
  nonzero : H ≠ 0
  zero : ∃ a, H a = 0

structure Highest (H : ℝ → ℝ) (N : ℕ) : Prop where
  positive : 0 < N
  attained : ∃ a, AtIndex H a N
  maximal : ∀ a, H a = 0 → analyticOrderAt H a ≤ ((2*N : ℕ) : ℕ∞)

theorem Shape.cont (h : Shape μ T H) : Continuous H :=
  continuous_iff_continuousAt.mpr fun x => (h.analytic x).continuousAt

theorem Shape.finite (h : Shape μ T H) :
    (Icc (0:ℝ) T ∩ {x | H x = 0}).Finite := by
  by_contra hi
  have hc : IsCompact (Icc (0:ℝ) T ∩ {x | H x = 0}) :=
    isCompact_Icc.inter_right (isClosed_eq h.cont continuous_const)
  obtain ⟨x,_,hx⟩ := exists_nhds_ne_inf_principal_neBot hc hi
  have ha : AnalyticOnNhd ℝ H univ := fun x _ => h.analytic x
  apply h.nonzero
  refine ha.eq_of_frequently_eq (z₀ := x) analyticOnNhd_const ?_
  exact (frequently_mem_iff_neBot.mpr hx).mono fun y hy => hy.2

theorem Shape.even (h : Shape μ T H) {a : ℝ} (ha : H a = 0) :
    ∃ d : ℕ, 0 < d ∧ AtIndex H a d := by
  have ht : analyticOrderAt H a ≠ ⊤ := by
    intro ht
    have hh : AnalyticOnNhd ℝ H univ := fun x _ => h.analytic x
    exact h.nonzero (hh.eq_of_eventuallyEq analyticOnNhd_const (analyticOrderAt_eq_top.mp ht))
  let n := analyticOrderNatAt H a
  have hn : analyticOrderAt H a = (n : ℕ∞) := (Nat.cast_analyticOrderNatAt ht).symm
  have hn0 : 0 < n := by
    apply Nat.pos_of_ne_zero
    intro he
    exact ((h.analytic a).analyticOrderAt_ne_zero.mpr ha) (by rw [hn, he]; rfl)
  obtain ⟨g,hg,hg0,hg'⟩ := (h.analytic a).analyticOrderAt_eq_natCast.mp hn
  have hgpos : 0 < g a := by
    by_contra! hle
    have hneg := hg.continuousAt.eventually (gt_mem_nhds (lt_of_le_of_ne hle hg0))
    obtain ⟨x,hx,hxa⟩ := (((hg'.and hneg).filter_mono
      (nhdsWithin_le_nhds (s := Ioi a))).and self_mem_nhdsWithin).exists
    have hh := h.nonneg x
    rw [hx.1, smul_eq_mul] at hh
    exact not_lt_of_ge hh (mul_neg_of_pos_of_neg (pow_pos (sub_pos.mpr hxa) _) hx.2)
  have hev : Even n := by
    by_contra he
    have hodd := Nat.not_even_iff_odd.mp he
    have hpos := hg.continuousAt.eventually (lt_mem_nhds hgpos)
    obtain ⟨x,⟨hx,hx'⟩,hxa⟩ := (((hg'.and hpos).filter_mono
      (nhdsWithin_le_nhds (s := Iio a))).and self_mem_nhdsWithin).exists
    have hh := h.nonneg x
    rw [hx, smul_eq_mul] at hh
    exact not_lt_of_ge hh (mul_neg_of_neg_of_pos (hodd.pow_neg_iff.mpr (sub_neg.mpr hxa)) hx')
  obtain ⟨d,hd⟩ := hev
  exact ⟨d,by omega,ha,by rw [hn,hd,two_mul]⟩

theorem Shape.highest (h : Shape μ T H) : ∃ N, Highest H N := by
  let Z := Icc (0:ℝ) T ∩ {x | H x = 0}
  have rep (x : ℝ) (hx : H x = 0) : ∃ y ∈ Z, analyticOrderAt H x = analyticOrderAt H y := by
    obtain ⟨n,hn,_⟩ := existsUnique_add_zsmul_mem_Ico h.period_pos x 0
    rw [zero_add] at hn
    refine ⟨x+n • T,⟨Ico_subset_Icc_self hn,(h.periodic.zsmul n x).trans hx⟩,?_⟩
    have hg : AnalyticAt ℝ (fun t => t+n • T) x := by fun_prop
    have hg' : deriv (fun t => t+n • T) x ≠ 0 := by simp
    have he := analyticOrderAt_comp_of_deriv_ne_zero (f := H) hg hg'
    rw [show H ∘ (fun t => t+n • T) = H from funext (h.periodic.zsmul n)] at he
    exact he
  obtain ⟨x,hx⟩ := h.zero
  obtain ⟨y,hy,_⟩ := rep x hx
  obtain ⟨z,hz,hm⟩ := h.finite.toFinset.exists_max_image (analyticOrderAt H)
    ⟨y,h.finite.mem_toFinset.mpr hy⟩
  simp only [Set.Finite.mem_toFinset] at hz hm
  obtain ⟨d,hd,hd'⟩ := h.even hz.2
  refine ⟨d,hd,⟨z,hd'⟩,fun a ha => ?_⟩
  obtain ⟨b,hb,he⟩ := rep a ha
  rw [he, ← hd'.2]
  exact hm b hb

/-- All regularity requirements on D, before deriving its sign at the zeros. -/
structure Corners (T : ℝ) (H D : ℝ → ℝ) : Prop where
  continuous : Continuous D
  periodic : Function.Periodic D T
  away : ∀ a, H a ≠ 0 → AnalyticAt ℝ D a
  left : ∀ a, H a = 0 → ∃ f, AnalyticAt ℝ f a ∧ D =ᶠ[𝓝[≤] a] f
  right : ∀ a, H a = 0 → ∃ f, AnalyticAt ℝ f a ∧ D =ᶠ[𝓝[≥] a] f

/-- The fast comparison rise in §2.5, before using the lower bound. -/
def RiseGap : Prop := ∀ (μ T : ℝ) (H D : ℝ → ℝ) (N : ℕ),
  Shape μ T H → Highest H N → Corners T H D → RiseEstimate μ T H D N

/-- Local analytic power estimates near the negative sides. -/
def SideGap : Prop := ∀ (μ T : ℝ) (H D : ℝ → ℝ) (N : ℕ),
  Shape μ T H → Highest H N → Offset T H D → SideCover H D N

/-- Local cost of traversing a strict highest zero, for arbitrary
loops of comparable amplitude. -/
def StrictGap : Prop := ∀ (μ T : ℝ) (H D : ℝ → ℝ) (N : ℕ),
  Shape μ T H → Highest H N → Offset T H D → Strict H D N → StrictCost μ T H D N

theorem Corners.toOffset (hg : RiseGap) (hs : Shape μ T H) (hm : Highest H N)
    (hc : Corners T H D) (hl : LowerBound μ T H D) : Offset T H D :=
  ⟨hc.continuous,hc.periodic,hc.away,hc.left,hc.right,
    offset_nonneg hm.positive hl (hg μ T H D N hs hm hc) hs.nonneg⟩

theorem incompatible_costs (cross : Lemma31) (hr : RiseGap) (hside : SideGap) (hq : StrictGap)
    (hs : Shape μ T H) {E : ℝ → ℝ} (hd : Corners T H D) (he : Corners T H E)
    (hp : ∀ x, 0 < D x + E x)
    (h₁ : LowerBound μ T H D ∧ ComparableSequence μ T H D)
    (h₂ : LowerBound μ T H E ∧ ComparableSequence μ T H E) : False := by
  obtain ⟨N,hm⟩ := hs.highest
  have hD := hd.toOffset hr hs hm h₁.1
  have hE := he.toOffset hr hs hm h₂.1
  have large (W : ℝ → ℝ) (hc : Corners T H W) (ho : Offset T H W)
      (hb : LowerBound μ T H W ∧ ComparableSequence μ T H W)
      (ht : Strict H W N) : 5 ≤ N :=
    large_index hs.period_pos hm.positive hs.cont hc.continuous hs.nonneg hb.1 hb.2
      (hr μ T H W N hs hm hc) (hside μ T H W N hs hm ho) (hq μ T H W N hs hm ho ht)
  obtain ⟨a,ha⟩ := hm.attained
  have hn : 5 ≤ N := by
    by_cases h : 0 < D a
    · exact large D hd hD h₁ ⟨a,ha,h⟩
    · exact large E he hE h₂ ⟨a,ha,by linarith [hp a]⟩
  have hprof : Profile μ T H N :=
    ⟨hs.mu_pos,hs.period_pos,hs.analytic,hs.periodic,hs.nonneg,hs.nonzero,
      hm.attained,hm.maximal,hn⟩
  exact cross μ T H D E N hprof hD hE (fun x _ => hp x)
    ⟨⟨h₁.1,h₁.2.high⟩,⟨h₂.1,h₂.2.high⟩⟩

end PrimePeriod.Rigidity
