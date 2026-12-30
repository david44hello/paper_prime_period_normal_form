-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import PrimePeriod.AnalyticFlowLocal
@[expose] public section
noncomputable section

open Set Filter Topology Metric
namespace PrimePeriod.Rigidity.AnalyticFlow
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

variable {F : E → E} {x y : E}

namespace Chart

variable (A : Chart F x) (B : Chart F y) (c : ℝ)

/-- Use the second solution family starting at the state reached at time c. -/
def restart (v : E) (t : ℝ) : E := B.flow (A.flow v c) (t - c)

def splice (v : E) (t : ℝ) : E :=
  if t ≤ c then A.flow v t else A.restart B c v t

lemma slice_analytic (hc : c ∈ Ioo A.lo A.hi) {v : E} (hv : v ∈ A.V) :
    AnalyticAt ℝ (fun w => A.flow w c) v :=
  (A.analytic v hv c hc).comp_of_eq (analyticAt_id.prod analyticAt_const) rfl

lemma restart_deriv {v : E} (hv : A.flow v c ∈ B.V) {t : ℝ}
    (ht : t - c ∈ Ioo B.lo B.hi) :
    HasDerivAt (A.restart B c v) (F (A.restart B c v t)) t :=
  (B.deriv _ hv _ ht).comp_sub_const t c

lemma restart_analytic (hc : c ∈ Ioo A.lo A.hi)
    {v : E} (hv : v ∈ A.V) (hv' : A.flow v c ∈ B.V)
    {t : ℝ} (ht : t - c ∈ Ioo B.lo B.hi) :
    AnalyticAt ℝ (Function.uncurry (A.restart B c)) (v, t) := by
  have h₁ : AnalyticAt ℝ (fun p : E × ℝ => A.flow p.1 c) (v, t) :=
    (A.slice_analytic c hc hv).comp_of_eq analyticAt_fst rfl
  have h₂ : AnalyticAt ℝ (fun p : E × ℝ => p.2 - c) (v, t) :=
    analyticAt_snd.fun_sub analyticAt_const
  exact (B.analytic _ hv' _ ht).comp_of_eq (h₁.prod h₂) rfl

variable [CompleteSpace E] in
/-- On the overlap uniqueness identifies the two formulas for every nearby initial state. -/
lemma splice_eq (hF : ∀ z, AnalyticAt ℝ F z) (hc : c ∈ Ioo A.lo A.hi)
    {v : E} (hv : v ∈ A.V) (hv' : A.flow v c ∈ B.V)
    {t : ℝ} (ht : t < A.hi) (ht' : t < c + B.hi) :
    A.splice B c v t = A.flow v t := by
  unfold splice
  split
  · rfl
  next h =>
    have hsub : Icc c t ⊆ Ioo A.lo A.hi := Icc_subset_Ioo hc.1 ht
    have hsub' (s : ℝ) (hs : s ∈ Icc c t) : s - c ∈ Ioo B.lo B.hi := by
      exact ⟨B.neg.trans_le (sub_nonneg.mpr hs.1), by linarith [hs.2]⟩
    apply uniqueOn hF (a := c) (b := t) (f := A.restart B c v) (g := A.flow v)
      (fun s hs => A.restart_deriv B c hv' (hsub' s hs))
      (fun s hs => A.deriv _ hv _ (hsub hs))
      (by simp only [restart, sub_self, B.start _ hv'])
    exact ⟨(lt_of_not_ge h).le, le_rfl⟩

/-- Both analyticity and the ODE transfer along a joint local equality. -/
lemma transfer {f g : E → ℝ → E} {v : E} {t : ℝ}
    (h : Function.uncurry f =ᶠ[𝓝 (v, t)] Function.uncurry g)
    (ha : AnalyticAt ℝ (Function.uncurry f) (v, t))
    (hd : HasDerivAt (f v) (F (f v t)) t) :
    AnalyticAt ℝ (Function.uncurry g) (v, t) ∧ HasDerivAt (g v) (F (g v t)) t := by
  have heq : f v =ᶠ[𝓝 t] g v :=
    h.comp_tendsto (show Tendsto (fun s => (v, s)) (𝓝 t) (𝓝 (v, t)) from
      tendsto_const_nhds.prodMk_nhds tendsto_id)
  rw [heq.eq_of_nhds] at hd
  exact ⟨ha.congr h, hd.congr_of_eventuallyEq heq.symm⟩

variable [CompleteSpace E]

/-- Restrict initial values to those that reach the second chart at time c.
On a neighborhood of the join the splice agrees with the first chart. -/
lemma append (hF : ∀ z, AnalyticAt ℝ F z)
    (hc₀ : 0 ≤ c) (hc : c ∈ Ioo A.lo A.hi) (hB : A.flow x c ∈ B.V) :
    ∃ D : Chart F x, D.hi = c + B.hi := by
  let W := A.V ∩ (fun v => A.flow v c) ⁻¹' B.V
  have hW : IsOpen W := by
    apply isOpen_iff_mem_nhds.mpr
    intro v hv
    exact inter_mem (A.isOpen.mem_nhds hv.1)
      ((A.slice_analytic c hc hv.1).continuousAt.preimage_mem_nhds (B.isOpen.mem_nhds hv.2))
  have h (v : E) (hv : v ∈ W) (t : ℝ) (ht : t ∈ Ioo A.lo (c + B.hi)) :
      AnalyticAt ℝ (Function.uncurry (A.splice B c)) (v, t) ∧
        HasDerivAt (A.splice B c v) (F (A.splice B c v t)) t := by
    by_cases htc : t ≤ c
    · have hta : t < A.hi := htc.trans_lt hc.2
      apply transfer (f := A.flow) _ (A.analytic v hv.1 _ ⟨ht.1, hta⟩)
        (A.deriv v hv.1 _ ⟨ht.1, hta⟩)
      filter_upwards [(hW.prod (isOpen_Iio.inter isOpen_Iio)).mem_nhds
        (show (v, t) ∈ W ×ˢ (Iio A.hi ∩ Iio (c + B.hi)) from ⟨hv, hta, ht.2⟩)] with p hp
      exact (A.splice_eq B c hF hc hp.1.1 hp.1.2 hp.2.1 hp.2.2).symm
    · have htc' : c < t := lt_of_not_ge htc
      have htb : t - c ∈ Ioo B.lo B.hi :=
        ⟨B.neg.trans (sub_pos.mpr htc'), by linarith [ht.2]⟩
      apply transfer (f := A.restart B c) _ (A.restart_analytic B c hc hv.1 hv.2 htb)
        (A.restart_deriv B c hv.2 htb)
      filter_upwards [continuousAt_snd.preimage_mem_nhds (Ioi_mem_nhds htc')] with p hp
      exact (ite_eq_right (not_le.mpr hp)).symm
  refine ⟨⟨W, A.lo, c + B.hi, A.splice B c, hW, ⟨A.mem, hB⟩, A.neg,
    add_pos_of_nonneg_of_pos hc₀ B.pos, ?_, fun v hv t ht => (h v hv t ht).1,
    fun v hv t ht => (h v hv t ht).2⟩, rfl⟩
  intro v hv
  simp only [splice, ite_eq_left hc₀, A.start v hv.1]

end Chart
end PrimePeriod.Rigidity.AnalyticFlow
