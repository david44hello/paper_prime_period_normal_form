-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Mathlib
@[expose] public section
noncomputable section
open Set Filter Topology Finset
namespace PrimePeriod

theorem shift_constant {U : Set ℝ} (hU : IsOpen U) (f : ℝ → ℝ → ℝ)
    (ht : ∀ t ∈ U, ∀ y, ContinuousAt (fun u ↦ f u y) t)
    (hy : ∀ t ∈ U, Continuous (f t))
    (hp : ∀ t ∈ U, Function.Periodic (f t) (2 * Real.pi))
    (hq : ∀ t ∈ U, Function.Periodic (f t) t) :
    ∀ t ∈ U, ∀ y, f t y = f t 0 := by
  let p : ℝ := 2 * Real.pi
  have hp0 : 0 < p := mul_pos (by norm_num) Real.pi_pos
  let : Fact (0 < p) := ⟨hp0⟩
  have hirr : ∀ t ∈ U, Irrational (t / p) → ∀ y, f t y = f t 0 := by
    intro t htU hi y
    have hper : Function.Periodic (f t) p := hp t htU
    have hd : DenseRange (fun n : ℤ ↦ n • (t : AddCircle p)) :=
      AddCircle.denseRange_zsmul_coe_iff.mpr hi
    have hd' : Dense (Set.range (fun n : ℤ ↦ n • (t : AddCircle p))) := hd
    have hc : Continuous (hper.lift : AddCircle p → ℝ) := by
      exact continuous_quot_lift _ (hy t htU)
    have heq : (hper.lift : AddCircle p → ℝ) = fun _ ↦ f t 0 := by
      refine Continuous.ext_on hd' hc continuous_const ?_
      rintro _ ⟨n, rfl⟩
      have hcoe : ((n • t : ℝ) : AddCircle p) = n • (t : AddCircle p) := by
        let q : ℝ →+ AddCircle p :=
          QuotientAddGroup.mk' (AddSubgroup.zmultiples p)
        change q (n • t) = n • q t
        rw [map_zsmul]
      change hper.lift (n • (t : AddCircle p)) = f t 0
      rw [← hcoe]
      change f t (n • t) = f t 0
      simpa only [zero_add] using (hq t htU).zsmul n 0
    exact congrFun heq (y : AddCircle p)
  intro t htU y
  by_contra hne
  have hdiff : ContinuousAt (fun u ↦ f u y - f u 0) t :=
    (ht t htU y).sub (ht t htU 0)
  have hopen : IsOpen {z : ℝ | z ≠ 0} :=
    (isClosed_singleton : IsClosed ({0} : Set ℝ)).isOpen_compl
  have hbad : ∀ᶠ u in 𝓝 t, f u y - f u 0 ≠ 0 :=
    hdiff.tendsto.eventually
      (show ∀ᶠ z in 𝓝 (f t y - f t 0), z ≠ 0 from
        hopen.mem_nhds (sub_ne_zero.mpr hne))
  have hmem : ∀ᶠ u in 𝓝 t, u ∈ U := hU.mem_nhds htU
  have hmul : Tendsto (fun r : ℝ ↦ r * p) (𝓝 (t / p)) (𝓝 t) := by
    have hc : Continuous (fun r : ℝ ↦ r * p) :=
      continuous_id.mul continuous_const
    simpa only [div_mul_cancel₀ _ hp0.ne'] using hc.tendsto (t / p)
  have hfreq : ∃ᶠ r in 𝓝 (t / p), Irrational r :=
    mem_closure_iff_frequently.mp (dense_irrational (t / p))
  obtain ⟨r, hr, hrU, hrne⟩ :=
    (hfreq.and_eventually (hmul.eventually (hmem.and hbad))).exists
  have hri : Irrational (r * p / p) := by
    simpa only [mul_div_cancel_right₀ _ hp0.ne'] using hr
  exact hrne (sub_eq_zero.mpr (hirr (r * p) hrU hri y))

end PrimePeriod
