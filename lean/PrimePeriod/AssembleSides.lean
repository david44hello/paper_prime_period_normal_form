-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import PrimePeriod.LocalLower
public import PrimePeriod.LowMatch
public import PrimePeriod.LowStrict
@[expose] public section
noncomputable section
open Set Filter Real Topology
namespace PrimePeriod.Crossing
variable {H D : ℝ → ℝ} {n N d j : ℕ} {μ T a c B K C ε u y A : ℝ}

def modelDomain (H D : ℝ → ℝ) (a : ℝ) (d j : ℕ) (A c K : ℝ) :=
  {y : ℝ | LocalModel d j A c K |y-a| (sqrt (H y)) (D y)}

theorem model_control (hn : 4 ≤ n) (hd : 0 < d) (hN : 3*N+1 ≤ 4*n)
    (hdN : d ≤ N) (hside : Side H D a d j A c) (ho : Ordered H D n) (hK : 0 < K) :
    Control H D n (modelDomain H D a d j A c K) := by
  have hslack := (sign_slack (j := j) hn hd).1.mpr (ho _ _ _ _ _ hside)
  constructor
  · exact ⟨K+K^2,by positivity, fun y hy ↦ high_side hn hd hslack hK (sqrt_nonneg _) hy⟩
  intro B hB
  rcases hslack.eq_or_lt with he | hs
  · have hm : Match H D n a d j A c := ⟨hside, ((sign_slack hn hd).2.mp he).symm⟩
    have horder := (match_indices hN hdN hside.positive hm.2).1
    obtain ⟨C,hC,hb⟩ := low_match hn hm horder hK hB
    refine ⟨C,hC,?_⟩
    intro ε he'
    filter_upwards [eventually_ge_atTop (0:ℝ)] with u hu y hy
    exact hb ε he' _ hu _ hy
  · exact ⟨1,one_pos,fun ε hε ↦ low_strict hd hs hK hB ε hε⟩

def OneSide (H D : ℝ → ℝ) (a e : ℝ) (d : ℕ) :=
  (∀ᶠ s : ℝ in 𝓝[>] 0, 0 ≤ D (a+e*s)) ∨
    ∃ j A c K, 0 < K ∧ Side H D a d j A c ∧
      ∀ᶠ s : ℝ in 𝓝[>] 0, LocalModel d j A c K s (sqrt (H (a+e*s))) (D (a+e*s))

theorem OneSide.control {e : ℝ} (hs : OneSide H D a e d) (he : e = 1 ∨ e = -1)
    (hn : 4 ≤ n) (hd : 0 < d) (hN : 3*N+1 ≤ 4*n)
    (hdN : d ≤ N) (ho : Ordered H D n) :
    ∃ S : Set ℝ, Control H D n S ∧ ∀ᶠ s : ℝ in 𝓝[>] 0, a+e*s ∈ S := by
  rcases hs with h | ⟨j,A,c,K,hK,hside,h⟩
  · exact ⟨{y | 0 ≤ D y}, control_nonneg hn (fun _ h ↦ h), h⟩
  refine ⟨_,model_control hn hd hN hdN hside ho hK,?_⟩
  filter_upwards [h, self_mem_nhdsWithin] with s hm hp
  have hs : 0 < s := hp
  have he' : |a + e*s - a| = s := by
    rw [add_sub_cancel_left,abs_mul,abs_of_pos hs]
    rcases he with rfl | rfl <;> simp
  change LocalModel _ _ _ _ _ _ _ _
  rw [he']
  exact hm

theorem control_at_zero (hn : 4 ≤ n) (hN : 3*N+1 ≤ 4*n)
    (hd : 0 < d) (hdN : d ≤ N) (ho : Ordered H D n)
    (h0 : 0 ≤ D a) (hl : OneSide H D a (-1) d) (hr : OneSide H D a 1 d) :
    ∃ S ∈ 𝓝 a, Control H D n S := by
  obtain ⟨S,hS,hs⟩ := hl.control (.inr rfl) hn hd hN hdN ho
  obtain ⟨V,hV,hv⟩ := hr.control (.inl rfl) hn hd hN hdN ho
  have hsing : Control H D n {a} := control_nonneg hn (by simpa)
  refine ⟨S ∪ V ∪ {a},?_, (hS.union hV).union hsing⟩
  have hh : Tendsto (fun y ↦ |y-a|) (𝓝 a) (𝓝 0) := by
    simpa using ((continuous_id.sub (continuous_const (y := a))).abs.tendsto a)
  have hh' := eventually_nhdsWithin_iff.mp (hs.and hv)
  filter_upwards [hh.eventually hh'] with y hy
  rcases lt_trichotomy y a with hy' | rfl | hy'
  · left; left
    have h := (hy (abs_pos.mpr (sub_ne_zero.mpr hy'.ne))).1
    rw [abs_of_neg (sub_neg.mpr hy'),show a + -1 * -(y-a) = y by ring] at h
    exact h
  · exact .inr rfl
  · left; right
    have h := (hy (abs_pos.mpr (sub_ne_zero.mpr hy'.ne'))).2
    simpa [abs_of_pos (sub_pos.mpr hy')] using h

theorem global_control (hp : Profile μ T H N) (ho : Offset T H D)
    (hN : 3*N+1 ≤ 4*n) (hord : Ordered H D n)
    (hs : ∀ a d, AtIndex H a d → 0 < d → D a = 0 →
      OneSide H D a (-1) d ∧ OneSide H D a 1 d) :
    Control H D n univ := by
  have hn : 4 ≤ n := by have := hp.large; omega
  apply control_everywhere hp.period_pos hp.periodic ho.periodic
  apply control_compact isCompact_Icc
  intro a _
  by_cases hz : H a = 0
  · rcases (ho.nonneg a hz).eq_or_lt with he | hpos
    · have hh : PrimePeriod.Rigidity.Shape μ T H :=
        ⟨hp.mu_pos,hp.period_pos,hp.analytic,hp.periodic,hp.nonneg,hp.nonzero,a,hz⟩
      obtain ⟨d,hd,hi⟩ := hh.even hz
      obtain ⟨hl,hr⟩ := hs a d hi hd he.symm
      exact control_at_zero hn hN hd (hp.index_le hi) hord he.le hl hr
    · exact ⟨{x | 0 < D x}, ho.continuous.continuousAt.preimage_mem_nhds (lt_mem_nhds hpos),
        control_nonneg hn fun _ h ↦ LT.lt.le h⟩
  · exact control_regular_near hn hp ho hz

end PrimePeriod.Crossing
