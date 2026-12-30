-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import PrimePeriod.Physical
public import PrimePeriod.Closing
public import PrimePeriod.Passage
@[expose] public section
noncomputable section
open Set Filter Topology Finset
namespace PrimePeriod

def CyclicJets (L : Edge) (a : Vertex) (μ : ℝ) (U : Set ℝ) :=
  ∀ p q : ℕ, 0 < q → p.Coprime q → step p q ∈ U → ∀ y : ℝ, ∀ j : ℕ,
    (∑ i ∈ range q, Passage.tcoef (fun z ↦
      transformed L a μ (y+i*step p q) 0 z (step p q)) j) = 0

structure AnalyticBranch (L : Edge) (a p : Vertex) (μ : ℝ) (U : Set ℝ) (R : ℝ) : Prop where
  pos : 0 < R
  regular : ∀ u ∈ U, ∀ y z, |z| < R → AnalyticAt ℝ (vertexMap a) (y,z,u)
  per : ∀ u ∈ U, ∀ z, Function.Periodic (fun y ↦ a y z u) (2*Real.pi)
  zero : ∀ u ∈ U, ∀ y, a y 0 u = 0
  phys : ∀ u ∈ U, ∀ z, |z| < R → ∀ y, Physical L a p μ y z u
  jets : CyclicJets L a μ U

variable {L : Edge} {a p : Vertex} {μ t R : ℝ} {I U : Set ℝ}

/-- Analytic continuation is done for each cycle on the same interval. -/
theorem sum_zero_of_jets {q : ℕ} {f : ℕ → ℝ → ℝ} (hr : 0 < R)
    (hf : ∀ i, ∀ z, |z| < R → AnalyticAt ℝ (f i) z)
    (hz : ∀ j, (∑ i ∈ range q, Passage.tcoef (f i) j) = 0)
    {z : ℝ} (h : |z| < R) : ∑ i ∈ range q, f i z = 0 := by
  let S := fun x ↦ ∑ i ∈ range q, f i x
  have ha : AnalyticOnNhd ℝ S (Ioo (-R) R) := by
    intro x hx
    exact Finset.analyticAt_fun_sum _ fun i _ ↦ hf i x (abs_lt.mpr hx)
  have h0 : (0:ℝ) ∈ Ioo (-R) R := ⟨neg_neg_of_pos hr,hr⟩
  have hh (j : ℕ) : iteratedDeriv j S 0 = 0 := by
    have hv := hz j
    simp only [Passage.tcoef, ← sum_div] at hv
    unfold S
    rw [iteratedDeriv_fun_sum (f := f) (fun i _ ↦ (hf i 0 (by simpa using hr)).contDiffAt)]
    exact (div_eq_zero_iff.mp hv).resolve_right (by positivity)
  have ht : analyticOrderAt S 0 = ⊤ := by
    by_contra hn
    have hle : ((analyticOrderNatAt S 0 + 1 : ℕ) : ℕ∞) ≤ analyticOrderAt S 0 :=
      (natCast_le_analyticOrderAt_iff_iteratedDeriv_eq_zero (ha 0 h0)).mpr (fun i _ ↦ hh i)
    have he := hle.trans_eq (Nat.cast_analyticOrderNatAt hn).symm
    exact (Nat.not_succ_le_self _) (by exact_mod_cast he)
  exact ha.eqOn_of_preconnected_of_eventuallyEq analyticOnNhd_const
    isPreconnected_Ioo h0 (analyticOrderAt_eq_top.mp ht) (abs_lt.mp h)

theorem AnalyticBranch.arg_an (h : AnalyticBranch L a p μ U R) (ht : t ∈ U)
    (y : ℝ) {d z : ℝ} (hz : |z| < R) (hw : |amp μ z d| < R) :
    AnalyticAt ℝ (Stages.arg a μ) (y,d,z,t) := by
  have hy : AnalyticAt ℝ (fun v : ℝ × ℝ × ℝ × ℝ ↦ v.1) (y,d,z,t) := analyticAt_fst
  have hs : AnalyticAt ℝ (fun v : ℝ × ℝ × ℝ × ℝ ↦ v.2) (y,d,z,t) := analyticAt_snd
  have hd := analyticAt_fst.comp hs
  have hzt := analyticAt_snd.comp hs
  have hz' := analyticAt_fst.comp hzt
  have ht' := analyticAt_snd.comp hzt
  have ha := (h.regular t ht y z hz).comp_of_eq (hy.prod hzt) rfl
  have hm := hz'.mul (((analyticAt_const (v := μ)).mul hd).rexp)
  have hb := (h.regular t ht (y+t+d) _ hw).comp_of_eq
    (((hy.add ht').add hd).prod (hm.prod ht')) rfl
  exact (hy.add ha).prod (((hd.add hb).sub ha).prod
    ((hz'.mul (((analyticAt_const (v := μ)).mul ha).rexp)).prod ht'))

def argSmall (a : Vertex) (μ R y d z t : ℝ) : Prop :=
  |d + a (y+t+d) (amp μ z d) t - a y z t| < R ∧ |amp μ z (a y z t)| < R

theorem AnalyticBranch.uniform_args (h : AnalyticBranch L a p μ U R)
    (ht : U ∈ 𝓝 t) {r : ℝ} (hr : 0 < r) :
    ∃ ε > 0, ∀ y d z u, |d| < ε → |z| < ε → |u-t| < ε → u ∈ U →
      argSmall a μ r y d z u := by
  refine tube (t₀ := t) (fun y d z u ↦ u ∈ U → argSmall a μ r y d z u) ?_ ?_
  · intro u d z y
    by_cases hu : u ∈ U
    · have hp (x w : ℝ) : a (x+2*Real.pi) w u = a x w u := h.per u hu w x
      simp only [argSmall, show y+2*Real.pi+u+d = y+u+d+2*Real.pi by ring, hp]
    · simp [hu]
  intro y
  have hu := mem_of_mem_nhds ht
  have h0 : |(0:ℝ)| < R := by simpa using h.pos
  have hg := (h.arg_an hu y h0 (d := 0) (by simpa [amp] using h.pos)).continuousAt
  have h1 := hg.snd.fst.abs
  have h2 := hg.snd.snd.fst.abs
  have ha : |(Stages.arg a μ (y,0,0,t)).2.1| < r := by
    simpa [Stages.arg,amp,h.zero t hu] using hr
  have hb : |(Stages.arg a μ (y,0,0,t)).2.2.1| < r := by
    simpa [Stages.arg,amp] using hr
  filter_upwards [h1.eventually (gt_mem_nhds ha),h2.eventually (gt_mem_nhds hb)] with v hv hv' _
  exact ⟨hv,hv'⟩

theorem AnalyticBranch.to_change (h : AnalyticBranch L a p μ U R) (hU : U ∈ 𝓝 t)
    (hI : IsOpen I) (hi : t ∈ I) (hd : CircleDomain L I) :
    ∃ V ⊆ I, t ∈ V ∧ ∃ r, Nonempty (StationaryChange L μ V r) := by
  obtain ⟨W,hW,ρ,hρ,hdom⟩ := hd t hi
  obtain ⟨ε,hε,hsmall⟩ := h.uniform_args hU hρ
  obtain ⟨η,hη,hηR,hamp⟩ := amp_small h.pos μ
  let V := I ∩ interior U ∩ interior W ∩ Metric.ball t ε
  have ht : t ∈ V := ⟨⟨⟨hi,mem_interior_iff_mem_nhds.mpr hU⟩,
    mem_interior_iff_mem_nhds.mpr hW⟩, Metric.mem_ball_self hε⟩
  have hv : IsOpen V := ((hI.inter isOpen_interior).inter isOpen_interior).inter Metric.isOpen_ball
  have vU : V ⊆ U := fun _ hx ↦ interior_subset hx.1.1.2
  have vW : V ⊆ W := fun _ hx ↦ interior_subset hx.1.2
  let r := min ε η
  have hr : 0 < r := lt_min hε hη
  have hr₀ : |(0:ℝ)| < r := by simpa using hr
  have hrR : r ≤ R := (min_le_right _ _).trans hηR
  have hs (u : ℝ) (hu : u ∈ V) (y d z : ℝ) (hd : |d| < r) (hz : |z| < r) :=
    hsmall y d z u (lt_min_iff.mp hd).1 (lt_min_iff.mp hz).1
      (by simpa [Metric.mem_ball,Real.dist_eq] using hu.2) (vU hu)
  have hm (u : ℝ) (hu : u ∈ V) (y d z : ℝ) (hd : |d| < r) (hz : |z| < r) :
      AnalyticAt ℝ (edgeMap L) (Stages.arg a μ (y,d,z,u)) :=
    (hdom _ (vW hu) _ _ (hs u hu y d z hd hz).1 (hs u hu y d z hd hz).2).2 _
  have ha (u : ℝ) (hu : u ∈ V) (y d z : ℝ) (hd : |d| < r) (hz : |z| < r) :
      AnalyticAt ℝ (edgeMap (transformed L a μ)) (y,d,z,u) :=
    (hm u hu y d z hd hz).comp (h.arg_an (vU hu) y (hz.trans_le hrR)
      (hamp _ _ (lt_min_iff.mp hd).2 (lt_min_iff.mp hz).2))
  refine ⟨V,fun _ hu ↦ hu.1.1.1,ht,r,⟨{
    a := a, openSet := hv, pos := hr
    regular := fun u hu y z hz ↦ h.regular _ (vU hu) _ _ (hz.trans_le hrR)
    zero := fun _ hu ↦ h.zero _ (vU hu)
    periodic := fun _ hu ↦ h.per _ (vU hu)
    analytic := ha
    phase := ?_
    stationary := ?_
    sums := ?_ }⟩⟩
  · intro u hu d z hd hz y
    have hp (x w : ℝ) : a (x+2*Real.pi) w u = a x w u := h.per u (vU hu) w x
    have hk := hs _ hu y d z hd hz
    dsimp only [transformed]
    rw [show y+2*Real.pi+u+d = y+u+d+2*Real.pi by ring, hp,hp,add_right_comm y]
    exact (hdom _ (vW hu) _ _ hk.1 hk.2).1 _
  · intro u hu y z hz
    exact diagonal_shift (h.phys _ (vU hu) _ (hz.trans_le hrR))
      (fun x ↦ h.regular _ (vU hu) x z (hz.trans_le hrR))
      (fun x ↦ hm _ hu x 0 z hr₀ hz) y
  · intro p' q hq hcop hstep y z hz
    rw [sum_zero_of_jets (q := q) (f := fun i w ↦
        transformed L a μ (y+i*step p' q) 0 w (step p' q)) hr
      (fun i w hw ↦ (ha _ hstep (y+i*step p' q) 0 w hr₀ hw).comp_of_eq
        (analyticAt_const.prod (analyticAt_const.prod (analyticAt_id.prod analyticAt_const))) rfl)
      (h.jets p' q hq hcop (vU hstep) y) hz, mul_zero]

end PrimePeriod
