-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import PrimePeriod.AssembleSides
public import PrimePeriod.NegativeGerm
public import PrimePeriod.PastLower
public import PrimePeriod.Transport
public import PrimePeriod.CrossingRise
@[expose] public section
noncomputable section
open Set Real Filter Topology
namespace PrimePeriod.Crossing

variable {H D : ℝ → ℝ} {μ T c B b : ℝ} {N n : ℕ}

def blendedFlux (hp : Profile μ T H N) (ho : Offset T H D)
    (hB : 0 < B) (hc : 0 < c) (b : ℝ) : Flux T where
  val := gVal B c b H D
  logDeriv := gLog B c b H D
  periodic y m := by simp only [gVal, hp.periodic y, ho.periodic y]
  cont := (g_cont hB hc b (continuous_iff_continuousAt.mpr
    fun x ↦ (hp.analytic x).continuousAt) ho.continuous).1
  smooth := (g_cont hB hc b (continuous_iff_continuousAt.mpr
    fun x ↦ (hp.analytic x).continuousAt) ho.continuous).2
  cut y := by simp [gVal,gate,clip]
  deriv := g_deriv hB hc b H D

theorem transport_of_integral (hFTC : MovingIntegralRule) : TransportGap := by
  intro μ T H D N n hp ho hmax hn hord
  have hn4 : 4 ≤ n := by have := hp.large; omega
  have hcontrol := global_control hp ho hn hord (fun a d ha hd h0 ↦
    ⟨negative_side hp ho ha hd h0 (.inr rfl), negative_side hp ho ha hd h0 (.inl rfl)⟩)
  obtain ⟨c,hc,hcut⟩ := exists_strict_cutoff hp ho
  obtain ⟨B,hB,hB'⟩ := hcontrol.localEstimate hc
  obtain ⟨K,hK,hlocal⟩ := hB' B le_rfl
  let g := blendedFlux hp ho hB hc (beta n)
  refine ⟨g.val,g.pastIntegral μ,g.primitive μ,K,hK,g.transfer hFTC hp.mu_pos.ne',
    hlocal,?_⟩
  apply pastEstimate_of_strictPast hp ho hmax hn hc hcut hK (B := 8*B/beta n)
  obtain ⟨hb,hb'⟩ := beta_range hn4
  filter_upwards [eventually_ge_atTop (exp 2)] with m hm y
  exact strict_lower hp ho hB hc hb (by linarith) y hm

theorem two_sign_of_integral (hFTC : MovingIntegralRule) : Lemma31 :=
  lemma31_of_estimates comparisonGap (transport_of_integral hFTC)


end PrimePeriod.Crossing
