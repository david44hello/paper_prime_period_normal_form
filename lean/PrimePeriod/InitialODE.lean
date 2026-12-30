-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import PrimePeriod.Flow
public import PrimePeriod.Rigidity
@[expose] public section
noncomputable section
open Filter Set Topology Real

namespace PrimePeriod.Rigidity.Initial
abbrev Space := (ℝ × ℝ) × (ℝ × ℝ)
abbrev Params := (ℝ × ℝ) × ℝ

def init (p : Params) : Space := (p.1,0,p.2)
def shift (s : ℝ) : Space := ((s,0),0,0)

def field (A C B : ℝ → ℝ) (μ : ℝ) (x : Space) : Space :=
  let y := x.1.1
  let r := x.1.2
  let v := x.2.1
  let z := x.2.2
  let u := r*v
  ((1,0), invMass A y u * z + drift C μ y u,
    r * (quad A y u * z^2 - linear C μ y u * z - source B μ y u))

variable {A C B : ℝ → ℝ} {μ T δ s : ℝ}
attribute [local fun_prop] analyticAt_fst analyticAt_snd

theorem analytic_field (h : Data A C B T μ) (x : Space) :
    AnalyticAt ℝ (field A C B μ) x := by
  let p := fun v : Space ↦ v.1.1 + v.1.2*v.2.1
  have hp : AnalyticAt ℝ p x := by unfold p; fun_prop
  have hA := (h.regA _ (mem_univ (p x))).comp hp
  have hA' := (h.regA _ (mem_univ (p x))).deriv.comp hp
  have hC := (h.regC _ (mem_univ (p x))).comp hp
  have hC' := (h.regC _ (mem_univ (p x))).deriv.comp hp
  have hB' := (h.regB _ (mem_univ (p x))).deriv.comp hp
  have hB := (h.regB _ (mem_univ (p x))).comp hp
  have hin := hA.inv (h.positive _).ne'
  have hq := hA'.div ((analyticAt_const (v := (2:ℝ))).mul (hA.pow 2))
    (mul_ne_zero (by norm_num) (pow_ne_zero 2 (h.positive _).ne'))
  have h1 : AnalyticAt ℝ (fun v : Space ↦ v.1.2) x := by fun_prop
  have h2 : AnalyticAt ℝ (fun v : Space ↦ v.2.1) x := by fun_prop
  have h3 : AnalyticAt ℝ (fun v : Space ↦ v.2.2) x := by fun_prop
  have hm := ((analyticAt_const (v := μ)).mul (h1.mul h2)).rexp
  have hm' := ((analyticAt_const (v := 2*μ)).mul (h1.mul h2)).rexp
  have hlin := hm.mul (hC'.add ((analyticAt_const (v := μ)).mul hC))
  have hsrc := (hm'.mul (hB'.add ((analyticAt_const (v := 2*μ)).mul hB))).div
    (analyticAt_const (v := (2:ℝ))) (by norm_num)
  exact (analyticAt_const (v := ((1,0):ℝ × ℝ))).prod
    (((hin.mul h3).add (hm.mul hC)).prod
      (h1.mul (((hq.mul (h3.pow 2)).sub (hlin.mul h3)).sub hsrc)))

theorem periodic_deriv {f : ℝ → ℝ} (hf : Function.Periodic f s) :
    Function.Periodic (deriv f) s := by
  intro x
  have he : (fun y ↦ f (y+s)) = f := funext hf
  have hh := deriv_comp_add_const f s x
  rw [he] at hh
  exact hh.symm

theorem periodic_field (h : Data A C B T μ) (n : ℤ) (x : Space) :
    field A C B μ (x + shift (n • T)) = field A C B μ x := by
  have hA := h.perA.zsmul n
  have hC := h.perC.zsmul n
  have hB := h.perB.zsmul n
  simp only [field,shift,Prod.fst_add,Prod.snd_add,add_zero,invMass,quad,drift,linear,source,
    add_right_comm x.1.1 (n • T), hA _,hC _,hB _,periodic_deriv hA _,periodic_deriv hC _,
    periodic_deriv hB _]

def reference (C : ℝ → ℝ) (y τ : ℝ) : Space :=
  ((y+τ,0),∫ x in (0:ℝ)..τ, C (y+x),0)

theorem reference_deriv (h : Data A C B T μ) (y τ : ℝ) :
    HasDerivAt (reference C y) (field A C B μ (reference C y τ)) τ := by
  have hc : Continuous (fun x ↦ C (y+x)) :=
    h.diffC.continuous.comp (continuous_const.add continuous_id)
  have hi := intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable 0 τ)
    (hc.stronglyMeasurableAtFilter _ _) hc.continuousAt
  have he : field A C B μ (reference C y τ) = ((1,0),C (y+τ),0) := by
    simp [field,reference,drift]
  rw [he]
  exact (((hasDerivAt_id' τ).const_add y).prodMk (hasDerivAt_const τ (0:ℝ))).prodMk
    (hi.prodMk (hasDerivAt_const τ (0:ℝ)))

def window (T δ : ℝ) := Ioo (-δ) (T+δ)

theorem window_mono {r : ℝ} (h : δ ≤ r) : window T δ ⊆ window T r :=
  Ioo_subset_Ioo (neg_le_neg h) (by linarith)

theorem window_contains (hd : 0 < δ) : Icc 0 T ⊆ window T δ :=
  fun _ hx ↦ ⟨(neg_lt_zero.mpr hd).trans_le hx.1, hx.2.trans_lt (lt_add_of_pos_right _ hd)⟩

structure Sol (F : Space → Space) (T δ : ℝ) (v : Space) (u : ℝ → Space) : Prop where
  initial : u 0 = v
  analytic : AnalyticOnNhd ℝ u (window T δ)
  solves : ∀ x ∈ window T δ, HasDerivAt u (F (u x)) x

variable {F : Space → Space} {u v : ℝ → Space} {x : Space}

theorem Sol.unique (h : Sol F T δ x u) (k : Sol F T δ x v)
    (hf : ∀ p, AnalyticAt ℝ F p) (ht : 0 < T) (hd : 0 < δ) :
    EqOn u v (window T δ) := by
  have h0 : (0:ℝ) ∈ window T δ := window_contains hd (left_mem_Icc.mpr ht.le)
  have hi := h.initial.trans k.initial.symm
  have hl : LocallyLipschitz F := (show ContDiff ℝ 1 F from
    contDiff_iff_contDiffAt.mpr fun p ↦ (hf p).contDiffAt).locallyLipschitz
  obtain ⟨K,S,hS,hK⟩ := hl (u 0)
  have hu := (h.solves _ h0).continuousAt.preimage_mem_nhds hS
  have hv := (k.solves _ h0).continuousAt.preimage_mem_nhds (hi ▸ hS : S ∈ 𝓝 (v 0))
  have he : u =ᶠ[𝓝 0] v := by
    refine ODE_solution_unique_of_eventually (v := fun _ ↦ F) (s := fun _ ↦ S)
      (Eventually.of_forall fun _ ↦ hK) ?_ ?_ hi
    · filter_upwards [isOpen_Ioo.mem_nhds h0,hu] with t ht' hu'
      exact ⟨h.solves t ht',hu'⟩
    · filter_upwards [isOpen_Ioo.mem_nhds h0,hv] with t ht' hv'
      exact ⟨k.solves t ht',hv'⟩
  exact h.analytic.eqOn_of_preconnected_of_eventuallyEq k.analytic isPreconnected_Ioo h0 he

theorem Sol.translate (h : Data A C B T μ) (k : Sol (field A C B μ) T δ x u) (n : ℤ) :
    Sol (field A C B μ) T δ (x+shift (n • T)) (fun τ ↦ u τ+shift (n • T)) := by
  refine ⟨by rw [k.initial],fun τ hτ ↦ (k.analytic _ hτ).add analyticAt_const,?_⟩
  intro τ hτ
  rw [periodic_field h n]
  exact (k.solves _ hτ).add_const _

end PrimePeriod.Rigidity.Initial
