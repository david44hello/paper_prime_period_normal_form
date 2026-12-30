-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import PrimePeriod.ResonanceStep
public import PrimePeriod.StageChange
@[expose] public section
noncomputable section
open Set Filter Topology
namespace PrimePeriod.Stages
open JetChanges Passage.ScaledLimits
variable {L : Edge} {μ : ℝ} {I : Set ℝ} {j : ℕ}

def Stage.vertex (S : Stage L μ I) (A : Coefficient I) (hj : 0 < j) : Stage L μ I :=
  S.applyChange (A.term j) 0 (A.reg hj) (fun t _ ↦ regularAt_zero t)

theorem Stage.vertex_edge (S : Stage L μ I) (A : Coefficient I) (hj : 0 < j) :
    (S.vertex A hj).edge = transformed S.edge (A.term j) μ := by
  rw [vertex,apply_edge]
  funext y d z t
  simp [residual,delta]

theorem Stage.drift_primitive (S : Stage L μ I) (h : Data L μ I)
    (hz : ResonantZero I (fun y t ↦ D S.edge t j y)) :
    ∃ A : Coefficient I, ∀ t ∈ I, ∀ y, difference A y t = D S.edge t j y := by
  apply solve_coefficient h.openSet h.inside _ _ hz
  · exact fun t ht ↦ (regular_D (S.data h ht) (S.positive h ht) j).per
  intro t ht y
  have ha := (S.data h ht).analytic_coef 1 j y
  have hk := (S.data h ht).analytic_coef 2 0 y
  exact ha.div ((analyticAt_const (v := (-2:ℝ))).mul hk) (S.positive h ht y).ne'

theorem Stage.vertex_order (S : Stage L μ I) (h : Data L μ I)
    (hj : 0 < j) (hv : Vanish S.edge I (2*j) j) (A : Coefficient I)
    (ha : ∀ t ∈ I, ∀ y, difference A y t = D S.edge t j y)
    (hz : ResonantZero I (fun y t ↦ U S.edge t j y)) :
    Vanish (S.vertex A hj).edge I (2*j) (j+1) ∧
    ResonantZero I (coef (S.vertex A hj).edge 0 (2*j)) := by
  have hh := StageChange.coefficients (fun t ht ↦ S.data h ht)
    (fun t ht ↦ hv.orders h.openSet ht) hj (fun t ht ↦ S.positive h ht)
    A.analytic ha μ
  rw [S.vertex_edge]
  constructor
  · intro t ht
    exact ⟨fun m hm y ↦ (hh t ht y).2.1 m hm,fun m hm y ↦ (hh t ht y).1 m (by omega)⟩
  intro p q hq hc ht y
  have he (x : ℝ) : coef (transformed S.edge (A.term j) μ) 0 (2*j) x (step p q) =
      U S.edge (step p q) j x / 2 := (hh _ ht x).2.2
  simp_rw [he]
  rw [← Finset.sum_div, ← mul_div_assoc,hz p q hq hc ht y,zero_div]

/-- Each stage includes the odd endpoint subtraction, the constant
correction, the vertex change, and the final even endpoint subtraction. -/
def advance (S : Stage L μ I) (h : Data L μ I) (hj : 0 < j)
    (A B C : Coefficient I) : Stage L μ I :=
  let S₁ := S.subtract A (odd_pos hj)
  let S₂ := S₁.subtract (S₁.constant h hj) hj
  (S₂.vertex B hj).subtract C (show 0 < 2*j by omega)

theorem next_stage (h : Data L μ I) (hs : SequenceTests L μ I)
    (prop : Rigidity.Proposition21) (S : Stage L μ I) (hj : 0 < j)
    (hv : Vanish S.edge I (oddOrder j) j) :
    ∃ A B C : Coefficient I,
      Vanish (advance S h hj A B C).edge I (oddOrder (j+1)) (j+1) := by
  have hz := S.odd_zero h hs hj hv
  obtain ⟨A,hA⟩ := S.kill_value h hv (odd_pos hj)
    (show j ≤ oddOrder j by unfold oddOrder; omega) hz
  let S₁ := S.subtract A (odd_pos hj)
  have hA' : Vanish S₁.edge I (2*j) j := by
    rw [show 2*j = oddOrder j+1 by unfold oddOrder; omega]
    exact hA
  let S₂ := S₁.subtract (S₁.constant h hj) hj
  obtain ⟨hS₂,hm⟩ := S₁.fix_drift h hj hA'
  obtain ⟨hD,hU⟩ := S₂.even_zero h hs prop hj hS₂ hm
  obtain ⟨B,hB⟩ := S₂.drift_primitive h hD
  obtain ⟨hv',hz'⟩ := S₂.vertex_order h hj hS₂ B hB hU
  obtain ⟨C,hC⟩ := (S₂.vertex B hj).kill_value h hv' (by omega) (by omega) hz'
  refine ⟨A,B,C,?_⟩
  rw [show oddOrder (j+1) = 2*j+1 by unfold oddOrder; omega]
  exact hC

/-- A coherent sequence, so coefficients can be tracked as the order increases. -/
structure Ladder (L : Edge) (μ : ℝ) (I : Set ℝ) (h : Data L μ I) where
  stage : ℕ → Stage L μ I
  first : stage 0 = initial L μ I
  order : ∀ m, Vanish (stage m).edge I (oddOrder (m+1)) (m+1)
  link : ∀ m, ∃ A B C, stage (m+1) = advance (stage m) h (Nat.succ_pos m) A B C

theorem build_ladder (h : Data L μ I) (hs : SequenceTests L μ I)
    (prop : Rigidity.Proposition21) : Nonempty (Ladder L μ I h) := by
  let P := fun m : ℕ ↦ {S : Stage L μ I // Vanish S.edge I (oddOrder (m+1)) (m+1)}
  have next (m : ℕ) (s : P m) :
      ∃ v : P (m+1), ∃ A B C, v.val = advance s.val h (Nat.succ_pos m) A B C := by
    obtain ⟨A,B,C,he⟩ := next_stage h hs prop s.val (Nat.succ_pos m) s.property
    exact ⟨⟨_,he⟩,A,B,C,rfl⟩
  choose go hg using next
  let f : ∀ m, P m := Nat.rec (motive := P) ⟨initial L μ I,start h⟩ go
  exact ⟨⟨fun m ↦ (f m).val,rfl,fun m ↦ (f m).property,fun m ↦ hg m (f m)⟩⟩

end PrimePeriod.Stages
