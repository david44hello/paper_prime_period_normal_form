-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Mathlib
public import PrimePeriod.RigidityContinuation

@[expose] public section
noncomputable section
namespace PrimePeriod.Rigidity

open Filter Set Real PrimePeriod.Crossing
open scoped Topology

namespace Compact

variable {l : Filter ℝ} {F G : ℝ → ℝ → ℝ} {f g : ℝ → ℝ}

/-- Uniform bounds on a family, eventually along the parameter filter. -/
def Bounded (l : Filter ℝ) (F : ℝ → ℝ → ℝ) : Prop :=
  ∃ K : ℝ, 0 < K ∧ ∀ᶠ a in l, ∀ t, |F a t| ≤ K

/-- Continuous convergence, locally uniform in the independent variable. -/
structure Limit (l : Filter ℝ) (F : ℝ → ℝ → ℝ) (f : ℝ → ℝ) : Prop where
  cont : Continuous f
  joint : ∀ x, Tendsto (fun z : ℝ × ℝ => F z.1 z.2) (l ×ˢ 𝓝 x) (𝓝 (f x))

theorem Limit.pt (h : Limit l F f) (x : ℝ) :
    Tendsto (fun a => F a x) l (𝓝 (f x)) :=
  (h.joint x).comp (tendsto_id.prodMk tendsto_const_nhds)

theorem Limit.loc (h : Limit l F f) : TendstoLocallyUniformly F f l := by
  rw [tendstoLocallyUniformly_iff_forall_tendsto]
  intro x
  exact (((h.cont.tendsto x).comp tendsto_snd).prodMk_nhds (h.joint x)).mono_right
    (nhds_le_uniformity _)

theorem Limit.uniform (h : Limit l F f) {s : Set ℝ} (hs : IsCompact s) :
    TendstoUniformlyOn F f l s :=
  tendstoLocallyUniformly_iff_forall_isCompact.mp h.loc _ hs

theorem Limit.periodic [l.NeBot] (h : Limit l F f) {T : ℝ}
    (hp : ∀ᶠ a in l, Function.Periodic (F a) T) : Function.Periodic f T :=
  fun x => tendsto_nhds_unique (h.pt (x+T)) ((h.pt x).congr' (hp.mono fun _ ha => (ha x).symm))

theorem Limit.deriv [l.NeBot] (hf : Limit l F f) (hg : Limit l G g)
    (hd : ∀ᶠ a in l, ∀ x, HasDerivAt (F a) (G a x) x) (x : ℝ) : HasDerivAt f (g x) x := by
  apply hasDerivAt_of_tendstoUniformlyOnFilter (tendstoLocallyUniformly_iff_filter.mp hg.loc x)
    _ (Eventually.of_forall hf.pt)
  filter_upwards [tendsto_fst.eventually hd] with z hz
  exact hz _

theorem Limit.mul (hf : Limit l F f) (hg : Limit l G g) :
    Limit l (fun a t => F a t * G a t) (fun t => f t * g t) :=
  ⟨hf.cont.mul hg.cont,fun x => (hf.joint x).mul (hg.joint x)⟩

theorem Limit.comp (hf : Limit l F f) {A : ℝ × ℝ → ℝ} (ha : Continuous A) :
    Limit l (fun a t => A (t,F a t)) (fun t => A (t,f t)) :=
  ⟨ha.comp (continuous_id'.prodMk hf.cont), fun x =>
    (ha.tendsto (x,f x)).comp (tendsto_snd.prodMk_nhds (hf.joint x))⟩

/-- Arzelà–Ascoli in filter form. The same ultrafilter works for several
families at once, even with no prior pointwise limit. -/
theorem extract (u : Ultrafilter ℝ) (hb : Bounded u F) (hd : Bounded u G)
    (hf : ∀ᶠ a in (u : Filter ℝ), ∀ t, HasDerivAt (F a) (G a t) t) :
    ∃ f, Limit u F f := by
  obtain ⟨K,hK,hb⟩ := hb
  obtain ⟨B,hB,hd⟩ := hd
  have he (t : ℝ) : ∃ y, Tendsto (fun a => F a t) u (𝓝 y) := by
    have hm : Icc (-K) K ∈ u.map (fun a => F a t) := by
      change ∀ᶠ a in (u : Filter ℝ), F a t ∈ Icc (-K) K
      exact hb.mono fun a h => abs_le.mp (h t)
    obtain ⟨y,_,hy⟩ := isCompact_Icc.ultrafilter_le_nhds' _ hm
    exact ⟨y,hy⟩
  choose f hlim using he
  have hl : ∀ᶠ a in (u : Filter ℝ), ∀ x y, dist (F a y) (F a x) ≤ B*dist y x := by
    filter_upwards [hd,hf] with a ha hd' x y
    simp only [dist_eq_norm]
    exact (convex_univ : Convex ℝ (univ : Set ℝ)).norm_image_sub_le_of_norm_deriv_le
      (fun t _ => (hd' t).differentiableAt)
      (fun t _ => by rw [(hd' t).deriv,Real.norm_eq_abs]; exact ha t) (mem_univ x) (mem_univ y)
  have hb' (x y : ℝ) : dist (f x) (f y) ≤ B*dist x y :=
    le_of_tendsto ((hlim x).dist (hlim y)) (hl.mono fun a ha => ha y x)
  have hc : Continuous f := (LipschitzWith.of_dist_le_mul (K := ⟨B,hB.le⟩) hb').continuous
  refine ⟨f,hc,fun x => ?_⟩
  have hh : Tendsto (fun z : ℝ × ℝ => B*dist z.2 x) ((u : Filter ℝ) ×ˢ 𝓝 x) (𝓝 0) := by
    simpa [Function.comp_def] using ((continuous_const (y := B)).mul (continuous_id'.dist
      (continuous_const (y := x)))).continuousAt.tendsto.comp
        (tendsto_snd (f := (u : Filter ℝ)) (g := 𝓝 x))
  rw [tendsto_iff_dist_tendsto_zero]
  have hpt := ((hlim x).comp (tendsto_fst (g := 𝓝 x))).dist
    (tendsto_const_nhds (x := f x))
  refine squeeze_zero' (Eventually.of_forall fun _ => dist_nonneg) ?_
    (by simpa using hh.add hpt)
  filter_upwards [tendsto_fst.eventually hl] with z hz
  exact (dist_triangle _ (F z.1 x) _).trans (add_le_add_left (hz x z.2) _)

theorem Limit.integral [l.NeBot] (h : Limit l F f) {T c : ℝ}
    (he : ∀ᶠ a in l, Continuous (F a) ∧ (∫ t in (0:ℝ)..T, F a t) = c) :
    (∫ t in (0:ℝ)..T, f t) = c := by
  have hz : TendstoUniformlyOn (fun a t => F a t - f t) 0 l (uIcc 0 T) := by
    rw [Metric.tendstoUniformlyOn_iff]
    intro ε hε
    filter_upwards [Metric.tendstoUniformlyOn_iff.mp (h.uniform isCompact_uIcc) ε hε] with a ha t ht
    simpa [Real.dist_eq,abs_sub_comm] using ha t ht
  have hi := hz.tendsto_intervalIntegral_nhds_zero (μ := MeasureTheory.volume)
  have hd : c - (∫ t in (0:ℝ)..T, f t) = 0 := by
    refine tendsto_nhds_unique tendsto_const_nhds (hi.congr' ?_)
    filter_upwards [he] with a ha
    rw [intervalIntegral.integral_sub (ha.1.intervalIntegrable _ _) (h.cont.intervalIntegrable _ _),
      ha.2]
  exact (sub_eq_zero.mp hd).symm

end Compact

end PrimePeriod.Rigidity
