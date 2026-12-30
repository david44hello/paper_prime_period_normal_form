-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import PrimePeriod.InitialODE
@[expose] public section
noncomputable section
open Filter Set Topology
namespace PrimePeriod.Rigidity.Initial

variable {A C B : ℝ → ℝ} {μ T δ r : ℝ} {F : Space → Space} {v : Space}

/-- The domain in initial states need only contain v. It is allowed to vary with v. -/
def Available (F : Space → Space) (T δ : ℝ) (v : Space) :=
  ∃ φ : Space → ℝ → Space, (∀ᶠ x in 𝓝 v, Sol F T δ x (φ x)) ∧
    ∀ τ ∈ window T δ, AnalyticAt ℝ (Function.uncurry φ) (v,τ)

theorem Available.mono (ha : Available F T δ v) (hr : r ≤ δ) : Available F T r v := by
  obtain ⟨φ,hφ,hreg⟩ := ha
  refine ⟨φ,?_,fun τ hτ ↦ hreg τ (window_mono hr hτ)⟩
  filter_upwards [hφ] with x hx
  exact ⟨hx.initial,fun u hu ↦ hx.analytic _ (window_mono hr hu),
    fun u hu ↦ hx.solves _ (window_mono hr hu)⟩

theorem Available.translate (h : Data A C B T μ)
    (ha : Available (field A C B μ) T δ v) (n : ℤ) :
    Available (field A C B μ) T δ (v + shift (n • T)) := by
  obtain ⟨φ,hφ,hreg⟩ := ha
  let z := shift (n • T)
  let ψ := fun (x : Space) τ ↦ φ (x-z) τ + z
  refine ⟨ψ,?_,?_⟩
  · have hh : Tendsto (fun x ↦ x-z) (𝓝 (v+z)) (𝓝 v) := by
      have hc : Continuous (fun x : Space ↦ x-z) := by fun_prop
      simpa only [add_sub_cancel_right] using hc.tendsto (v+z)
    filter_upwards [hh.eventually hφ] with x hx
    have hu := Sol.translate h hx n
    change Sol _ _ _ (x-z+z) (ψ x) at hu
    rwa [sub_add_cancel] at hu
  intro τ hτ
  have hg : AnalyticAt ℝ (fun w : Space × ℝ ↦ (w.1 - z,w.2)) (v+z,τ) :=
    (analyticAt_fst.sub analyticAt_const).prod analyticAt_snd
  exact ((hreg τ hτ).comp_of_eq hg (by simp)).add analyticAt_const

def Uniform (F : Space → Space) (T δ y : ℝ) :=
  ∀ r p : ℝ, |r| < δ → |p| < δ → Available F T δ ((y,r),0,p)

theorem uniform_mono {y : ℝ} (h : Uniform F T δ y) (hr : r ≤ δ) : Uniform F T r y :=
  fun a p ha hp ↦ (h a p (ha.trans_le hr) (hp.trans_le hr)).mono hr

theorem local_window (hflow : FlowPrinciple) (h : Data A C B T μ) (y : ℝ) :
    ∃ r > 0, ∀ᶠ x in 𝓝 y, Uniform (field A C B μ) T r x := by
  obtain ⟨V,d,φ,hV,hv,hd,hinit,hreg,_⟩ :=
    hflow Space (field A C B μ) (reference C y) T h.period (analytic_field h)
      (fun τ _ ↦ reference_deriv h _ _)
  have hv0 : ((y,(0:ℝ)),(0:ℝ),(0:ℝ)) ∈ V := by simpa [reference] using hv
  obtain ⟨ε,hε,hball⟩ := Metric.isOpen_iff.mp hV _ hv0
  refine ⟨min d ε, lt_min hd hε, ?_⟩
  filter_upwards [Metric.ball_mem_nhds y hε] with x hx
  intro r p hr hp
  have hz : ((x,r),(0:ℝ),p) ∈ V := by
    apply hball
    simp only [Metric.mem_ball,Prod.dist_eq,max_lt_iff,dist_self] at hx ⊢
    exact ⟨⟨hx, by simpa [Real.dist_eq] using (lt_min_iff.mp hr).2⟩,
      hε,by simpa [Real.dist_eq] using (lt_min_iff.mp hp).2⟩
  apply Available.mono (δ := d) _ (min_le_left _ _)
  refine ⟨φ,?_,fun τ hτ ↦ (hreg _ hz τ hτ).1⟩
  filter_upwards [hV.mem_nhds hz] with z hz'
  exact ⟨hinit _ hz',fun τ hτ ↦ (hreg _ hz' τ hτ).1.curry_right,
    fun τ hτ ↦ (hreg _ hz' τ hτ).2⟩

theorem common_window (hflow : FlowPrinciple) (h : Data A C B T μ) :
    ∃ δ > 0, ∀ y, Uniform (field A C B μ) T δ y := by
  let P := fun s : Set ℝ ↦ ∃ δ > 0, ∀ y ∈ s, Uniform (field A C B μ) T δ y
  have hcomp : P (Icc 0 T) := by
    refine isCompact_Icc.induction_on (p := P) ⟨1,one_pos,by simp⟩ ?_ ?_ ?_
    · rintro S U hsub ⟨d,hd,hU⟩
      exact ⟨d,hd,fun x hx ↦ hU _ (hsub hx)⟩
    · rintro S U ⟨d,hd,hS⟩ ⟨e,he,hU⟩
      refine ⟨min d e,lt_min hd he,?_⟩
      rintro y (hy|hy)
      · exact uniform_mono (hS y hy) (min_le_left _ _)
      · exact uniform_mono (hU y hy) (min_le_right _ _)
    · intro x _
      obtain ⟨r,hr,hh⟩ := local_window hflow h x
      exact ⟨{y | Uniform (field A C B μ) T r y},nhdsWithin_le_nhds hh,
        r,hr,fun _ hy ↦ hy⟩
  obtain ⟨d,hd,hu⟩ := hcomp
  refine ⟨d,hd,?_⟩
  intro y r p hr hp
  obtain ⟨n,hn,_⟩ := existsUnique_add_zsmul_mem_Ico h.period y 0
  rw [zero_add] at hn
  have hh := Available.translate h (hu _ (Ico_subset_Icc_self hn) r p hr hp) (-n)
  simpa [shift,neg_smul] using hh

/-- Select the solution independently at each state. Local uniqueness makes
this selection jointly analytic on the common time interval. -/
def orbit (F : Space → Space) (T δ : ℝ) (v : Space) : ℝ → Space :=
  Classical.epsilon (Sol F T δ v)

theorem Available.sol (ha : Available F T δ v) : Sol F T δ v (orbit F T δ v) := by
  obtain ⟨φ,hφ,_⟩ := ha
  exact Classical.epsilon_spec (show ∃ u, Sol F T δ v u from ⟨φ v,hφ.self_of_nhds⟩)

theorem Available.reg (ha : Available F T δ v) (hf : ∀ p, AnalyticAt ℝ F p)
    (ht : 0 < T) (hd : 0 < δ) {τ : ℝ} (hτ : τ ∈ window T δ) :
    AnalyticAt ℝ (Function.uncurry (orbit F T δ)) (v,τ) := by
  obtain ⟨φ,hφ,hreg⟩ := ha
  apply (hreg _ hτ).congr
  filter_upwards [hφ.prod_nhds (eventually_mem_set.mpr (isOpen_Ioo.mem_nhds hτ))] with p hp
  have ho : Sol F T δ p.1 (orbit F T δ p.1) :=
    Classical.epsilon_spec (show ∃ u, Sol F T δ p.1 u from ⟨_,hp.1⟩)
  exact hp.1.unique ho hf ht hd hp.2

end PrimePeriod.Rigidity.Initial
