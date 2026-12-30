-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Mathlib

@[expose] public section
noncomputable section
namespace PrimePeriod.Passage
open Filter Topology Finset

/-- A sequence of cycles. The anchor is site zero. We write the size as Q+1. -/
structure Grid where
  y : ℝ
  Q : ℕ → ℕ
  t : ℕ → ℝ
  t₀ : ℝ
  q₀ : ℕ
  hq : 0 < q₀

namespace Grid
variable (G : Grid)
abbrev Site (n : ℕ) := Fin (G.Q n + 1)
abbrev Row := (n : ℕ) → G.Site n → ℝ
def phase (n : ℕ) (i : G.Site n) := G.y + i.val * G.t n
def ν (n : ℕ) := G.t n - G.t₀
def T := ((2 : ℕ) : ℝ) * Real.pi / G.q₀
theorem T_pos : 0 < G.T := by
  have := G.hq
  unfold T
  positivity

/-- The rational orbit written in increasing order, equally spaced by T. -/
def proj (f : ℝ → ℝ) (x : ℝ) :=
  (∑ j ∈ range G.q₀, f (x + j * G.T)) / G.q₀

def mean (a : G.Row) (n : ℕ) :=
  (∑ i, a n i) / ((G.Q n + 1 : ℕ) : ℝ)

def center (a : G.Row) : G.Row := fun n i => a n i - G.mean a n

def fwd (a : G.Row) : G.Row := fun n i =>
  (a n (finRotate _ i) - a n i) / G.ν n

def bwd (a : G.Row) : G.Row := fun n i =>
  (a n i - a n ((finRotate _).symm i)) / G.ν n

theorem mean_fwd (a : G.Row) (n : ℕ) : G.mean (G.fwd a) n = 0 := by
  simp only [mean, fwd, ← Finset.sum_div, sum_sub_distrib,
    Equiv.sum_comp (finRotate _) (a n), sub_self, zero_div]

theorem mean_add_mul (a w : G.Row) (c : ℕ → ℝ) (n : ℕ) :
    G.mean (fun m i => a m i + w m i * c m) n =
      G.mean a n + G.mean w n * c n := by
  simp only [mean, sum_add_distrib, ← sum_mul, add_div, div_mul_eq_mul_div]

theorem shift {f : ℝ → ℝ} (hf : Function.Periodic f G.T) :
    Function.Periodic f (2 * Real.pi) := by
  have hq : (G.q₀ : ℝ) ≠ 0 := by exact_mod_cast G.hq.ne'
  simpa [T, mul_div_cancel₀ _ hq] using hf.nat_mul G.q₀

end Grid

structure Regular (T : ℝ) (f : ℝ → ℝ) : Prop where
  an : ∀ x, AnalyticAt ℝ f x
  per : Function.Periodic f T

variable {G : Grid} {a b : G.Row} {f g : ℝ → ℝ}

theorem Regular.cont {T : ℝ} (hf : Regular T f) : Continuous f :=
  continuous_iff_continuousAt.mpr fun x => (hf.an x).continuousAt

theorem Regular.bound (hf : Regular (2 * Real.pi) f) :
    ∃ C : ℝ, 0 < C ∧ ∀ x, |f x| ≤ C := by
  obtain ⟨C,h⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 2 * Real.pi)).exists_bound_of_continuousOn
    hf.cont.continuousOn
  refine ⟨max C 1, lt_of_lt_of_le zero_lt_one (le_max_right _ _), fun x => ?_⟩
  obtain ⟨y, hy, he⟩ := hf.per.exists_mem_Ico₀ (by positivity) x
  rw [he, ← Real.norm_eq_abs]
  exact le_trans (h y ⟨hy.1, hy.2.le⟩) (le_max_left _ _)

/-- Uniform o(1) on the varying finite cycles. -/
def Close (G : Grid) (a : G.Row) (f : ℝ → ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, ∀ i, |a n i - f (G.phase n i)| < ε

structure Matches (G : Grid) (a : G.Row) (f : ℝ → ℝ) : Prop where
  reg : Regular (2 * Real.pi) f
  close : Close G a f

theorem Close.anchor (ha : Close G a f) :
    Tendsto (fun n => a n 0) atTop (𝓝 (f G.y)) := by
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  filter_upwards [ha ε hε] with n hn
  simpa [Real.dist_eq, Grid.phase] using hn 0

namespace Matches
theorem congr (ha : Matches G a f) (he : ∀ᶠ n in atTop, ∀ i, a n i = b n i) :
    Matches G b f := by
  refine ⟨ha.reg, fun ε hε => ?_⟩
  filter_upwards [ha.close ε hε, he] with n hn en i
  rw [← en]
  exact hn i

theorem scalar {c : ℕ → ℝ} {z : ℝ} (h : Tendsto c atTop (𝓝 z)) :
    Matches G (fun n _ => c n) (fun _ => z) := by
  refine ⟨⟨fun _ => analyticAt_const, fun _ => rfl⟩, fun ε hε => ?_⟩
  filter_upwards [Metric.tendsto_nhds.mp h ε hε] with n hn i
  exact (Real.dist_eq _ _ ▸ hn : |c n - z| < ε)

theorem const (G : Grid) (c : ℝ) : Matches G (fun _ _ => c) (fun _ => c) :=
  scalar tendsto_const_nhds

theorem add (ha : Matches G a f) (hb : Matches G b g) :
    Matches G (fun n i => a n i + b n i) (fun x => f x + g x) := by
  refine ⟨⟨fun x => (ha.reg.an x).add (hb.reg.an x),
    fun x => by rw [ha.reg.per x, hb.reg.per x]⟩, fun ε hε => ?_⟩
  filter_upwards [ha.close _ (half_pos hε), hb.close _ (half_pos hε)] with n hn kn i
  rw [add_sub_add_comm]
  exact (abs_add_le _ _).trans_lt (by linarith [hn i, kn i])

theorem sub (ha : Matches G a f) (hb : Matches G b g) :
    Matches G (fun n i => a n i - b n i) (fun x => f x - g x) := by
  refine ⟨⟨fun x => (ha.reg.an x).sub (hb.reg.an x),
    fun x => by rw [ha.reg.per x, hb.reg.per x]⟩, fun ε hε => ?_⟩
  filter_upwards [ha.close _ (half_pos hε), hb.close _ (half_pos hε)] with n hn kn i
  rw [sub_sub_sub_comm]
  exact (abs_sub _ _).trans_lt (by linarith [hn i, kn i])

theorem mul (ha : Matches G a f) (hb : Matches G b g) :
    Matches G (fun n i => a n i * b n i) (fun x => f x * g x) := by
  obtain ⟨A,hA,hf⟩ := ha.reg.bound
  obtain ⟨B,hB,hg⟩ := hb.reg.bound
  refine ⟨⟨fun x => (ha.reg.an x).mul (hb.reg.an x),
    fun x => by rw [ha.reg.per x, hb.reg.per x]⟩, fun ε hε => ?_⟩
  have hd : 0 < ε / (A + B + 1) := by positivity
  filter_upwards [ha.close _ hd, hb.close _ hd, hb.close 1 one_pos] with n hn kn bn i
  let x := G.phase n i
  have hbi : |b n i| ≤ B + 1 := by
    linarith [abs_sub_abs_le_abs_sub (b n i) (g x), bn i, hg x]
  calc
    _ = |(a n i - f x) * b n i + f x * (b n i - g x)| := by
      congr 1
      dsimp [x]
      ring
    _ ≤ _ := abs_add_le _ _
    _ < ε / (A+B+1) * (B+1) + A * (ε / (A+B+1)) := by
      rw [abs_mul, abs_mul]
      exact add_lt_add
        ((mul_le_mul_of_nonneg_left hbi (abs_nonneg _)).trans_lt
          (mul_lt_mul_of_pos_right (hn i) (by positivity))) (by
            exact (mul_le_mul_of_nonneg_right (hf x) (abs_nonneg _)).trans_lt
              (mul_lt_mul_of_pos_left (kn i) hA))
    _ = ε := by field_simp; ring

theorem sum {ι : Type} {s : Finset ι} {A : ι → G.Row} {F : ι → ℝ → ℝ}
    (h : ∀ j ∈ s, Matches G (A j) (F j)) :
    Matches G (fun n i => ∑ j ∈ s, A j n i) (fun x => ∑ j ∈ s, F j x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using const G 0
  | @insert j s hj ih =>
    simp only [sum_insert hj]
    exact (h j (by simp)).add (ih fun k hk => h k (by simp [hk]))
end Matches


def circleMean (f : ℝ → ℝ) : ℝ := (∫ x in 0..2 * Real.pi, f x) / (2 * Real.pi)

/-- The grid sampling statement preceding Lemma 4.1, only for exact samples. -/
def Sampling (G : Grid) : Prop :=
  ∀ f : ℝ → ℝ, Continuous f → Function.Periodic f (2 * Real.pi) →
    Tendsto (G.mean (fun n i => f (G.phase n i))) atTop (𝓝 (circleMean f))

theorem Matches.mean (ha : Matches G a f) (hs : Sampling G) :
    Tendsto (G.mean a) atTop (𝓝 (circleMean f)) := by
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  have h := hs f ha.reg.cont ha.reg.per
  filter_upwards [Metric.tendsto_nhds.mp h _ (half_pos hε), ha.close _ (half_pos hε)]
    with n hn he
  refine lt_of_le_of_lt (dist_triangle _ _ _)
    ((add_lt_add_of_le_of_lt ?_ hn).trans_eq (add_halves ε))
  rw [Real.dist_eq, Grid.mean, Grid.mean, ← sub_div, ← sum_sub_distrib, abs_div,
    abs_of_pos (by positivity : (0 : ℝ) < ((G.Q n + 1 : ℕ) : ℝ)), div_le_iff₀ (by positivity)]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  refine (sum_le_sum fun i _ => (he i).le).trans ?_
  simp [Grid.Site, mul_comm]

theorem Grid.integral_proj (G : Grid) (hc : Continuous f) :
    (∫ x in 0..G.T, G.proj f x) = (∫ x in 0..2 * Real.pi, f x) / G.q₀ := by
  have hq : (G.q₀ : ℝ) ≠ 0 := by exact_mod_cast G.hq.ne'
  unfold Grid.proj
  rw [intervalIntegral.integral_div, intervalIntegral.integral_finsetSum]
  · congr 1
    have ht : (G.q₀ : ℝ) * G.T = 2 * Real.pi := by
      rw [Grid.T, Nat.cast_ofNat]
      field_simp
    have h := intervalIntegral.sum_integral_adjacent_intervals
      (a := fun j => (j : ℝ) * G.T) (n := G.q₀) (f := f)
      (μ := MeasureTheory.volume) (fun _ _ => hc.intervalIntegrable _ _)
    simp only [Nat.cast_zero, zero_mul, ht, Nat.cast_add, Nat.cast_one, add_mul, one_mul] at h
    rw [← h]
    refine sum_congr rfl fun j _ => ?_
    rw [intervalIntegral.integral_comp_add_right, zero_add, add_comm G.T]
  · exact fun j _ => (hc.comp (continuous_id.add continuous_const)).intervalIntegrable _ _

theorem Matches.zero_action (ha : Matches G a f) (hs : Sampling G)
    (hz : ∀ᶠ n in atTop, G.mean a n = 0) :
    (∫ x in 0..G.T, G.proj f x) = 0 := by
  have h : circleMean f = 0 := tendsto_nhds_unique (ha.mean hs)
    (tendsto_const_nhds.congr' (EventuallyEq.symm hz))
  have hπ : 2 * Real.pi ≠ 0 := by positivity
  have hi := (div_eq_zero_iff.mp h).resolve_right hπ
  rw [G.integral_proj ha.reg.cont, hi, zero_div]

/-- Lemma 4.1 for analytic data. The primitive is analytic since its derivative is.
The normalization of the primitive is immaterial here. -/
def Primitive (G : Grid) : Prop :=
  ∀ (D : G.Row → G.Row), D = G.bwd ∨ D = G.fwd →
    ∀ (a : G.Row) (f : ℝ → ℝ), Matches G (D a) f →
      ∃ F, Regular G.T F ∧ Close G (G.center a) F ∧
        ∀ x, HasDerivAt F (G.proj f x) x

theorem uncenter {F : ℝ → ℝ} {m : ℝ} (hf : Regular G.T F)
    (ha : Close G (G.center a) F) (hm : Tendsto (G.mean a) atTop (𝓝 m)) :
    Regular G.T (fun x => F x + m) ∧ Matches G a (fun x => F x + m) := by
  refine ⟨⟨fun x => (hf.an x).add analyticAt_const, fun x => by rw [hf.per x]⟩, ?_⟩
  have h : Matches G (G.center a) F := ⟨⟨hf.an, G.shift hf.per⟩, ha⟩
  exact (h.add (Matches.scalar hm)).congr
    (Eventually.of_forall fun n i => sub_add_cancel _ _)

/-- The scalar equation for the missing mean, with no a priori bounds on that mean. -/
theorem recover_mean (hs : Sampling G) {w v p u : G.Row} {W V : ℝ → ℝ}
    (hw : Matches G w W) (hp : ∀ x, 0 < W x) (hv : Matches G v V)
    (he : ∀ᶠ n in atTop, ∀ i, G.fwd u n i = v n i + w n i * G.mean p n) :
    Tendsto (G.mean p) atTop (𝓝 (-circleMean V / circleMean W)) := by
  have hpos : 0 < circleMean W := div_pos
    (intervalIntegral.intervalIntegral_pos_of_pos (hw.reg.cont.intervalIntegrable _ _)
      hp (by positivity)) (by positivity)
  have hwm := hw.mean hs
  refine ((hv.mean hs).neg.div hwm hpos.ne').congr' ?_
  filter_upwards [he, hwm.eventually_ne hpos.ne'] with n hn hwne
  have hz := G.mean_fwd u n
  have heq : G.mean (G.fwd u) n =
      G.mean (fun m i => v m i + w m i * G.mean p m) n := by
    unfold Grid.mean
    simp_rw [hn]
    rfl
  rw [heq, G.mean_add_mul] at hz
  apply (div_eq_iff hwne).mpr
  dsimp
  linarith

/-- A single positive degree of the induction. Only the two inhomogeneous
terms and the inverse stiffness have known profiles at entry. -/
theorem passage_step (hs : Sampling G) (hl : Primitive G)
    {w v d p u : G.Row} {W V D : ℝ → ℝ}
    (hw : Matches G w W) (hwpos : ∀ x, 0 < W x)
    (hv : Matches G v V) (hd : Matches G d D)
    (he : ∀ᶠ n in atTop, ∀ i, G.fwd u n i = v n i + w n i * p n i)
    (hb : ∀ᶠ n in atTop, ∀ i, G.bwd p n i = d n i)
    (hy : Tendsto (fun n => u n 0) atTop (𝓝 0)) :
    ∃ U P, Regular G.T U ∧ Regular G.T P ∧ Matches G u U ∧ Matches G p P ∧
      U G.y = 0 ∧ (∀ x, HasDerivAt P (G.proj D x) x) ∧
      ∀ x, HasDerivAt U (G.proj (fun z => V z + W z * P z) x) x := by
  obtain ⟨F,hF,hc,hF'⟩ := hl G.bwd (.inl rfl) p D
    (hd.congr (hb.mono fun _ hn i => (hn i).symm))
  have hcp : Matches G (G.center p) F := ⟨⟨hF.an, G.shift hF.per⟩, hc⟩
  have hm := recover_mean (p := p) (u := u) hs hw hwpos (hv.add (hw.mul hcp)) (by
    filter_upwards [he] with n hn i
    rw [hn, Grid.center]
    ring)
  obtain ⟨hP,hp⟩ := uncenter hF hc hm
  have hu' := (hv.add (hw.mul hp)).congr (b := G.fwd u) (he.mono fun _ hn i => (hn i).symm)
  obtain ⟨H,hH,hh,hH'⟩ := hl G.fwd (.inr rfl) u _ hu'
  have hm' : Tendsto (G.mean u) atTop (𝓝 (0 - H G.y)) :=
    (hy.sub hh.anchor).congr' (Eventually.of_forall fun n => sub_sub_cancel _ _)
  obtain ⟨hU,hu⟩ := uncenter hH hh hm'
  exact ⟨_, _, hU, hP, hu, hp, by simp, fun x => (hF' x).add_const _,
    fun x => (hH' x).add_const _⟩


/-! Each index h of a motion is the coefficient of r^(h+1).
The constant term is zero by construction. Edge indices start at zero. -/

abbrev Motion := ℕ → ℝ
abbrev Edge := ℕ → ℕ → ℕ → ℝ

abbrev Series := PowerSeries ℝ
abbrev cf (n : ℕ) := PowerSeries.coeff (R := ℝ) n
def series (u : Motion) : Series := PowerSeries.mk (Nat.casesOn · 0 u)

@[simp] theorem cf_series (u : Motion) (n : ℕ) : cf (n+1) (series u) = u n := by
  simp [cf, series]

@[simp] theorem const_series (u : Motion) : PowerSeries.constantCoeff (series u) = 0 := rfl

/-- Series in displacement or velocity with coefficients in ℝ[[r]]. -/
abbrev Bi := PowerSeries Series
abbrev col (j : ℕ) := PowerSeries.coeff (R := Series) j

/-- Substitution into a series with amplitude-series coefficients. Every
coefficient is a finite sum because the motion has zero constant term. -/
def plug (u : Motion) (A : Bi) : Series :=
  PowerSeries.mk fun n => ∑ j ∈ range (n+1), cf n (col j A * series u ^ j)

theorem cf_plug (u : Motion) (A : Bi) (n : ℕ) :
    cf n (plug u A) = ∑ j ∈ range (n+1), cf n (col j A * series u ^ j) :=
  PowerSeries.coeff_mk _ _

theorem cc_plug (u : Motion) (A : Bi) :
    PowerSeries.constantCoeff (plug u A) = PowerSeries.constantCoeff (col 0 A) := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply]
  change cf 0 _ = _
  rw [cf_plug]
  simp [cf, PowerSeries.coeff_zero_eq_constantCoeff_apply]

/-- Group a trivariate edge by powers of velocity. -/
def slice (A : Edge) (b : ℕ) : Bi :=
  PowerSeries.mk fun a => PowerSeries.mk fun c => A a b c

def raw (A : Edge) (u v : Motion) : Series :=
  plug v (PowerSeries.mk fun b => plug u (slice A b))

def cut (h : ℕ) (u : Motion) : Motion := fun j => if j < h then u j else 0

def lower (L : Edge) (h : ℕ) (u g : Motion) :=
  cf (h+1) (raw L (cut h u) (cut h g))

def Edge.mom (L : Edge) : Edge := fun a b c => -((b : ℝ)+1) * L a (b+1) c
def Edge.force (L : Edge) : Edge := fun a b c => -((a : ℝ)+1) * L (a+1) b c
def Edge.stiff (L : Edge) : ℝ := -((2 : ℕ) : ℝ) * L 0 2 0

theorem lower_congr {u g v w : Motion} {h : ℕ} (L : Edge)
    (hu : ∀ j < h, u j = v j) (hg : ∀ j < h, g j = w j) :
    lower L h u g = lower L h v w := by
  have he : cut h u = cut h v := by
    funext j
    by_cases hj : j < h
    · simp [cut, hj, hu j hj]
    · simp [cut, hj]
  have hf : cut h g = cut h w := by
    funext j
    by_cases hj : j < h
    · simp [cut, hj, hg j hj]
    · simp [cut, hj]
  rw [lower, he, hf, lower]

abbrev Family (G : Grid) (α : Type) := (n : ℕ) → G.Site n → α

/-- The sampled version of uniform Taylor convergence, also recording
analyticity and full-circle periodicity of each limiting coefficient. -/
def TaylorLimit (G : Grid) (L : Family G Edge) (M : ℝ → Edge) : Prop :=
  ∀ a b c, Matches G (fun n i => L n i a b c) (fun x => M x a b c)

variable {L : Family G Edge} {M : ℝ → Edge}

theorem TaylorLimit.mom (hc : TaylorLimit G L M) :
    TaylorLimit G (fun n i => Edge.mom (L n i)) (fun x => Edge.mom (M x)) :=
  fun a b c => (Matches.const G (-((b : ℝ)+1))).mul (hc a (b+1) c)

theorem TaylorLimit.force (hc : TaylorLimit G L M) :
    TaylorLimit G (fun n i => Edge.force (L n i)) (fun x => Edge.force (M x)) :=
  fun a b c => (Matches.const G (-((a : ℝ)+1))).mul (hc (a+1) b c)

/-- Convergence at each degree of a substituted formal series. -/
def Tracks (G : Grid) (A : Family G Series) (F : ℝ → Series) : Prop :=
  ∀ n, Matches G (fun m i => cf n (A m i)) (fun x => cf n (F x))

namespace Tracks
variable {A B : Family G Series} {F H : ℝ → Series}

theorem mul (ha : Tracks G A F) (hb : Tracks G B H) :
    Tracks G (fun m i => A m i * B m i) (fun x => F x * H x) := by
  intro n
  simp only [cf, PowerSeries.coeff_mul]
  exact Matches.sum fun j _ => (ha j.1).mul (hb j.2)

theorem pow (ha : Tracks G A F) (j : ℕ) :
    Tracks G (fun m i => A m i ^ j) (fun x => F x ^ j) := by
  induction j with
  | zero =>
    simp only [pow_zero]
    exact fun n => Matches.const G _
  | succ k ih =>
    simp only [pow_succ]
    exact ih.mul ha

theorem subst {D : Family G Bi} {E : ℝ → Bi} {u : Family G Motion} {U : ℝ → Motion}
    (hc : ∀ j, Tracks G (fun m i => col j (D m i)) (fun x => col j (E x)))
    (hu : Tracks G (fun m i => series (u m i)) (fun x => series (U x))) :
    Tracks G (fun m i => plug (u m i) (D m i)) (fun x => plug (U x) (E x)) := by
  intro n
  simp_rw [cf_plug]
  exact Matches.sum fun j _ => ((hc j).mul (hu.pow j)) n

theorem clip {u : Family G Motion} {U : ℝ → Motion} {h : ℕ}
    (hu : ∀ j < h, Matches G (fun n i => u n i j) (fun x => U x j)) :
    Tracks G (fun m i => series (cut h (u m i))) (fun x => series (cut h (U x))) := by
  rintro (_ | j)
  · simp only [cf, PowerSeries.coeff_zero_eq_constantCoeff_apply, const_series]
    exact Matches.const G 0
  · by_cases hj : j < h
    · simpa only [cf_series, cut, ite_eq_left hj] using hu j hj
    · simp only [cf_series, cut, ite_eq_right hj]
      exact Matches.const G 0
end Tracks

/-- Passage through a polynomial of arbitrary fixed degree, using only
lower-degree convergence. No degree-independent estimates enter here. -/
theorem TaylorLimit.eval (hc : TaylorLimit G L M)
    {u v : Family G Motion} {U V : ℝ → Motion} {h : ℕ}
    (hu : ∀ j < h, Matches G (fun n i => u n i j) (fun x => U x j))
    (hv : ∀ j < h, Matches G (fun n i => v n i j) (fun x => V x j)) :
    Matches G (fun n i => lower (L n i) h (u n i) (v n i))
      (fun x => lower (M x) h (U x) (V x)) := by
  unfold lower raw
  refine Tracks.subst ?_ (Tracks.clip hv) (h+1)
  intro b
  simp only [col, PowerSeries.coeff_mk]
  refine Tracks.subst ?_ (Tracks.clip hu)
  intro a c
  simp only [slice, col, cf, PowerSeries.coeff_mk]
  exact hc a b c

theorem Matches.inv (ha : Matches G a f) (hf : ∀ x, 0 < f x) :
    Matches G (fun n i => (a n i)⁻¹) (fun x => (f x)⁻¹) := by
  have hr : Regular (2 * Real.pi) (fun x => (f x)⁻¹) :=
    ⟨fun x => (ha.reg.an x).inv (hf x).ne', fun x => by rw [ha.reg.per x]⟩
  obtain ⟨C,hC,hb⟩ := hr.bound
  have hlo (x : ℝ) : C⁻¹ ≤ f x := by
    have h := hb x
    rw [abs_of_pos (inv_pos.mpr (hf x))] at h
    exact (inv_le_comm₀ hC (hf x)).mpr h
  refine ⟨hr, fun ε hε => ?_⟩
  have hd : 0 < C⁻¹ / 2 := by positivity
  filter_upwards [ha.close _ hd, ha.close (ε * (C⁻¹/2 * C⁻¹)) (by positivity)] with n hn kn i
  let x := G.phase n i
  have hi : C⁻¹/2 ≤ a n i := by linarith [(abs_lt.mp (hn i)).1, hlo x]
  have ha' := hd.trans_le hi
  change |(a n i)⁻¹ - (f x)⁻¹| < ε
  have he : (a n i)⁻¹ - (f x)⁻¹ = (f x - a n i) / (a n i * f x) := by
    have hx := hf x
    field_simp
  rw [he, abs_div, abs_sub_comm, abs_of_pos (mul_pos ha' (hf x)),
    div_lt_iff₀ (mul_pos ha' (hf x))]
  exact (kn i).trans_le (mul_le_mul_of_nonneg_left
    (mul_le_mul hi (hlo x) (by positivity) ha'.le) hε.le)


/-- Exactly the zero and linear terms needed at r = 0. -/
def Edge.Base (L : Edge) : Prop :=
  0 < Edge.stiff L ∧ ∀ a b, b < 2 → L a b 0 = 0

/-- Scaled displacement and negative velocity derivative, padded arbitrarily
after the tested degree. The velocity is a difference, not independent data. -/
structure Finite (G : Grid) where
  L : Family G Edge
  u : Family G Motion
  p : Family G Motion
  N : ℕ → ℕ

namespace Finite
variable (J : Finite G)
def velocity : Family G Motion := fun n i h => G.fwd (fun m k => J.u m k h) n i
def term (A : Family G Edge) (h : ℕ) : G.Row :=
  fun n i => lower (A n i) h (J.u n i) (J.velocity n i)

/-- At order h+1, only -∂g L has a linear term in the unknown coefficients.
The first vertex may move at finite n. Its rescaled coefficients tend to zero. -/
structure Stationary : Prop where
  base : ∀ n i, Edge.Base (J.L n i)
  tested : Tendsto J.N atTop atTop
  anchor : ∀ h, Tendsto (fun n => J.u n 0 h) atTop (𝓝 0)
  momentum : ∀ n h, h < J.N n → ∀ i,
    J.p n i h = Edge.stiff (J.L n i) * J.velocity n i h +
      J.term (fun m j => Edge.mom (J.L m j)) h n i
  balance : ∀ n h, h < J.N n → ∀ i, G.bwd (fun m j => J.p m j h) n i =
    J.term (fun m j => Edge.force (J.L m j)) h n i
  value : ∀ n h, h < J.N n → G.mean (J.term J.L h) n = 0

/-- Each degree carries the estimates needed in all later degrees. -/
structure Profile (h : ℕ) where
  U : ℝ → ℝ
  P : ℝ → ℝ
  V : ℝ → ℝ
  regU : Regular G.T U
  regP : Regular G.T P
  zero : U G.y = 0
  pos : Matches G (fun n i => J.u n i h) U
  mom : Matches G (fun n i => J.p n i h) P
  vel : Matches G (fun n i => J.velocity n i h) V

abbrev Past (h : ℕ) := ∀ j, j < h → J.Profile j
def pastU {h : ℕ} (r : J.Past h) (x : ℝ) : Motion :=
  fun j => if hj : j < h then (r j hj).U x else 0
def pastV {h : ℕ} (r : J.Past h) (x : ℝ) : Motion :=
  fun j => if hj : j < h then (r j hj).V x else 0

structure Laws (M : ℝ → Edge) {h : ℕ} (r : J.Past h) (z : J.Profile h) : Prop where
  momentum : ∀ x, z.P x = Edge.stiff (M x) * z.V x +
    lower (Edge.mom (M x)) h (J.pastU r x) (J.pastV r x)
  position : ∀ x, HasDerivAt z.U (G.proj z.V x) x
  balance : ∀ x, HasDerivAt z.P (G.proj
    (fun y => lower (Edge.force (M y)) h (J.pastU r y) (J.pastV r y)) x) x
  value : (∫ x in 0..G.T, G.proj
    (fun y => lower (M y) h (J.pastU r y) (J.pastV r y)) x) = 0

theorem isolate {k v p c : ℝ} (hk : k ≠ 0) :
    p = k*v + c ↔ v = -1 * k⁻¹ * c + k⁻¹ * p := by
  constructor
  · intro e
    rw [e]
    field_simp
    ring
  · intro e
    rw [e]
    field_simp
    ring

theorem extend (hs : Sampling G) (hl : Primitive G)
    (hj : J.Stationary) (hc : TaylorLimit G J.L M)
    (hm : ∀ x, 0 < Edge.stiff (M x)) (h : ℕ) (r : J.Past h) :
    ∃ z, J.Laws M r z := by
  have hu : ∀ j < h, Matches G (fun n i => J.u n i j) (fun x => J.pastU r x j) := by
    intro j hj
    simpa only [pastU, dite_eq_left hj] using (r j hj).pos
  have hv : ∀ j < h, Matches G (fun n i => J.velocity n i j) (fun x => J.pastV r x j) := by
    intro j hj
    simpa only [pastV, dite_eq_left hj] using (r j hj).vel
  have hk : Matches G (fun n i => Edge.stiff (J.L n i)) (fun x => Edge.stiff (M x)) :=
    (Matches.const G (-2)).mul (hc 0 2 0)
  have hw := hk.inv hm
  have hb := ((Matches.const G (-1)).mul hw).mul (hc.mom.eval hu hv)
  have hd := hc.force.eval hu hv
  have ht := hj.tested.eventually (eventually_gt_atTop h)
  obtain ⟨U,P,hU,hP,hup,hpp,hy,hP',hU'⟩ :=
    passage_step (u := fun n i => J.u n i h) (p := fun n i => J.p n i h)
      hs hl hw (fun x => inv_pos.mpr (hm x)) hb hd (by
        filter_upwards [ht] with n hn i
        exact (isolate (hj.base n i).1.ne').mp (hj.momentum n h hn i))
      (ht.mono fun n hn => hj.balance n h hn) (hj.anchor h)
  have hg := (hb.add (hw.mul hpp)).congr (b := fun n i => J.velocity n i h) (by
    filter_upwards [ht] with n hn i
    exact ((isolate (hj.base n i).1.ne').mp (hj.momentum n h hn i)).symm)
  refine ⟨⟨U, P, _, hU, hP, hy, hup, hpp, hg⟩, ?_, hU', hP', ?_⟩
  · intro x
    exact (isolate (hm x).ne').mpr rfl
  · have hz : ∀ᶠ n in atTop, G.mean (J.term J.L h) n = 0 :=
      ht.mono fun n hn => hj.value n h hn
    exact (hc.eval hu hv).zero_action hs hz

/-- Strong recursion retains the exact prefix of choices in every extension. -/
def assemble (next : ∀ h, J.Past h → J.Profile h) (h : ℕ) : J.Profile h :=
  next h (fun j _ => assemble next j)
termination_by h

theorem all_degrees (hs : Sampling G) (hl : Primitive G)
    (hj : J.Stationary) (hc : TaylorLimit G J.L M)
    (hm : ∀ x, 0 < Edge.stiff (M x)) :
    ∃ z : ∀ h, J.Profile h, ∀ h, J.Laws M (fun j _ => z j) (z h) := by
  choose next hn using J.extend hs hl hj hc hm
  refine ⟨J.assemble next, fun h => ?_⟩
  rw [assemble.eq_1 J next h]
  exact hn h (fun j _ => J.assemble next j)

end Finite


/-! ## Coefficient calculus for the two actions

All series below are in the amplitude. In particular, at a fixed x the
effective velocity is a different series from the microscopic velocity.
The same displacement is used at all q₀ translates. -/


/-- Six Taylor series at a given displacement. Subscript u denotes a total
partial derivative at fixed velocity, including the shift in the phase. -/
structure Quadratic where
  K : Series
  Ku : Series
  B : Series
  Bu : Series
  R : Series
  Ru : Series

namespace Quadratic

def half : Series := PowerSeries.C (1 / 2 : ℝ)
def momentum (q : Quadratic) (v : Series) := q.K * (v - q.B)
def force (q : Quadratic) (v : Series) :=
  half * q.Ku * (v - q.B)^2 - q.momentum v * q.Bu - q.Ru
def value (q : Quadratic) (v : Series) := q.R - half * q.K * (v - q.B)^2

/-- Jets with invertible stiffness. -/
def valid (q : Quadratic) : Prop := 0 < PowerSeries.constantCoeff q.K

def W (q : Quadratic) := q.K⁻¹
def Wu (q : Quadratic) := -(q.Ku * q.W ^ 2)
def speed (q : Quadratic) (p : Series) := q.B + q.W * p
def load (q : Quadratic) (p : Series) := -(half * q.Wu * p^2) - q.Bu * p - q.Ru
def cost (q : Quadratic) (p : Series) := q.R - half * q.W * p^2

variable {q : Quadratic} {v p : Series}
theorem unit (hq : q.valid) : q.K * q.W = 1 := PowerSeries.mul_inv_cancel q.K
  (ne_of_gt hq)

theorem eliminate (hq : q.valid) (he : p = q.momentum v) :
    v = q.speed p ∧ q.force v = q.load p ∧ q.value v = q.cost p := by
  have e : v - q.B = q.W * p := by
    rw [he, momentum, ← mul_assoc, mul_comm q.W, unit hq, one_mul]
  refine ⟨by unfold speed; rw [← e]; ring, ?_, ?_⟩
  · unfold force load Wu
    rw [← he, e]
    ring
  · unfold value cost
    rw [e]
    linear_combination -(half * q.W * p^2) * unit hq

end Quadratic

namespace Grid

variable (G : Grid)
def avg (F : ℝ → Series) (x : ℝ) : Series :=
  PowerSeries.C (G.q₀ : ℝ)⁻¹ * ∑ j ∈ range G.q₀, F (x + j * G.T)

theorem coeff_avg (F : ℝ → Series) (x : ℝ) (n : ℕ) :
    cf n (G.avg F x) = G.proj (fun z => cf n (F z)) x := by
  simp only [cf, avg, PowerSeries.coeff_C_mul, map_sum, proj, div_eq_mul_inv]
  rw [mul_comm]

theorem avg_add (F H : ℝ → Series) (x : ℝ) :
    G.avg (fun y => F y + H y) x = G.avg F x + G.avg H x := by
  simp only [avg, sum_add_distrib, mul_add]

theorem avg_sub (F H : ℝ → Series) (x : ℝ) :
    G.avg (fun y => F y - H y) x = G.avg F x - G.avg H x := by
  simp only [avg, sum_sub_distrib, mul_sub]

theorem avg_neg (F : ℝ → Series) (x : ℝ) :
    G.avg (fun y => -(F y)) x = -(G.avg F x) := by
  simp only [avg, sum_neg_distrib, mul_neg]

theorem avg_mul (F : ℝ → Series) (p : Series) (x : ℝ) :
    G.avg (fun y => F y * p) x = G.avg F x * p := by
  simp only [avg, ← sum_mul, mul_assoc]

theorem mul_avg (F : ℝ → Series) (p : Series) (x : ℝ) :
    G.avg (fun y => p * F y) x = p * G.avg F x := by
  simp only [avg, ← mul_sum]
  ring

theorem avg_positive {F : ℝ → Series} (hF : ∀ y, 0 < PowerSeries.constantCoeff (F y))
    (x : ℝ) : 0 < PowerSeries.constantCoeff (G.avg F x) := by
  have hq := G.hq
  rw [avg, map_mul, PowerSeries.constantCoeff_C, map_sum]
  exact mul_pos (by positivity) (sum_pos (fun j _ => hF _) ⟨0,mem_range.mpr hq⟩)

/-- Freeze the slow displacement and average the reciprocal stiffness,
the drift, and the potential. -/
def effective (Q : ℝ → Quadratic) (x : ℝ) : Quadratic where
  K := (G.avg (fun y => (Q y).W) x)⁻¹
  Ku := -(G.avg (fun y => (Q y).Wu) x * ((G.avg (fun y => (Q y).W) x)⁻¹)^2)
  B := G.avg (fun y => (Q y).B) x
  Bu := G.avg (fun y => (Q y).Bu) x
  R := G.avg (fun y => (Q y).R) x
  Ru := G.avg (fun y => (Q y).Ru) x

variable {Q : ℝ → Quadratic}
theorem Wpos (hQ : ∀ y, (Q y).valid) (x : ℝ) :
    0 < PowerSeries.constantCoeff (G.avg (fun y => (Q y).W) x) := by
  refine G.avg_positive (fun y => ?_) x
  rw [Quadratic.W, PowerSeries.constantCoeff_inv]
  exact inv_pos.mpr (hQ y)

open Quadratic in
theorem homogenize (hQ : ∀ y, (Q y).valid)
    (v : ℝ → Series) (p : Series) (x : ℝ)
    (he : ∀ j ∈ range G.q₀, p = (Q (x + j * G.T)).momentum (v (x + j * G.T))) :
    p = (G.effective Q x).momentum (G.avg v x) ∧
    (G.effective Q x).force (G.avg v x) = G.avg (fun y => (Q y).force (v y)) x ∧
    (G.effective Q x).value (G.avg v x) = G.avg (fun y => (Q y).value (v y)) x := by
  let w := G.avg (fun y => (Q y).W) x
  have hw : w⁻¹ * w = 1 := PowerSeries.inv_mul_cancel w (G.Wpos hQ x).ne'
  have hv : G.avg v x = G.avg (fun y => (Q y).speed p) x := by
    unfold avg
    congr 1
    exact sum_congr rfl fun j hj => (eliminate (hQ _) (he j hj)).1
  have hf : G.avg (fun y => (Q y).force (v y)) x = G.avg (fun y => (Q y).load p) x := by
    unfold avg
    congr 1
    exact sum_congr rfl fun j hj => (eliminate (hQ _) (he j hj)).2.1
  have ha : G.avg (fun y => (Q y).value (v y)) x = G.avg (fun y => (Q y).cost p) x := by
    unfold avg
    congr 1
    exact sum_congr rfl fun j hj => (eliminate (hQ _) (he j hj)).2.2
  have hd : G.avg v x - (G.effective Q x).B = w * p := by
    rw [hv]
    unfold speed
    rw [avg_add, avg_mul]
    exact add_sub_cancel_left _ _
  have hm : p = (G.effective Q x).momentum (G.avg v x) := by
    rw [momentum, hd]
    change p = w⁻¹ * (w * p)
    rw [← mul_assoc, hw, one_mul]
  refine ⟨hm, ?_, ?_⟩
  · rw [force, ← hm, hd, hf]
    unfold load
    rw [avg_sub, avg_sub, avg_neg, avg_mul, mul_avg, avg_mul]
    let du := G.avg (fun y => (Q y).Wu) x
    change half * (-(du * (w⁻¹)^2)) * (w*p)^2 - p * _ - _ =
      -(half * du * p^2) - _ - _
    dsimp only [effective]
    linear_combination -(half * du * p^2 * (w⁻¹ * w + 1)) * hw
  · rw [value, hd, ha]
    unfold cost
    rw [avg_sub, avg_mul, mul_avg]
    change _ - half * w⁻¹ * (w*p)^2 = _ - half * w * p^2
    dsimp only [effective]
    linear_combination -(half * w * p^2) * hw

end Grid


/-- A Taylor template at x, evaluated on arbitrary trial displacement
and velocity series. These identities contain no equations of motion, grid,
or action constraint. They specify the three formal substitutions before
any averaging. -/
structure Template (M : ℝ → Edge) (Q : ℝ → Motion → Quadratic) : Prop where
  positive : ∀ x, 0 < Edge.stiff (M x)
  valid : ∀ x u, (Q x u).valid
  momentum : ∀ x u v, (Q x u).momentum (series v) =
    series (fun h => Edge.stiff (M x) * v h + lower (Edge.mom (M x)) h u v)
  force : ∀ x u v, (Q x u).force (series v) =
    series (fun h => lower (Edge.force (M x)) h u v)
  value : ∀ x u v, (Q x u).value (series v) =
    series (fun h => lower (M x) h u v)

/-- Components are indexed by *positive* powers starting at one. -/
def tangent (U : ℝ → Motion) (x : ℝ) := series fun h => deriv (fun y => U y h) x

def effectiveAt (G : Grid) (Q : ℝ → Motion → Quadratic) (U : ℝ → Motion) (x : ℝ) :=
  G.effective (fun y => Q y (U x)) x

theorem Grid.reg_proj (G : Grid) (hf : Regular (2 * Real.pi) f) :
    Regular G.T (G.proj f) := by
  constructor
  · intro x
    unfold Grid.proj
    simp only [div_eq_mul_inv]
    exact (Finset.analyticAt_fun_sum _ fun j _ =>
      (hf.an _).comp (analyticAt_id.add analyticAt_const)).mul analyticAt_const
  · intro x
    have hq : (G.q₀ : ℝ) ≠ 0 := by exact_mod_cast G.hq.ne'
    have hT : G.q₀ * G.T = 2 * Real.pi := by rw [T, Nat.cast_ofNat]; field_simp
    have he (j : ℕ) : x + G.T + j * G.T = x + ((j+1 : ℕ) : ℝ) * G.T := by
      push_cast
      ring
    unfold Grid.proj
    congr 1
    apply sub_eq_zero.mp
    simp_rw [he]
    rw [← sum_sub_distrib]
    simpa only [hT, hf.per x, Nat.cast_zero, zero_mul, add_zero, sub_self] using
      sum_range_sub (fun j => f (x + j * G.T)) G.q₀

/-- Euler–Lagrange in momentum form with p = -∂v L. The equality of series
and the action condition include the coefficient of degree zero. -/
structure Solution (G : Grid) (Q : ℝ → Motion → Quadratic) (U P : ℝ → Motion) : Prop where
  regU : ∀ h, Regular G.T (fun x => U x h)
  regP : ∀ h, Regular G.T (fun x => P x h)
  anchor : ∀ h, U G.y h = 0
  momentum : ∀ x, series (P x) = (effectiveAt G Q U x).momentum (tangent U x)
  balance : ∀ x, tangent P x = (effectiveAt G Q U x).force (tangent U x)
  action : ∀ n, Regular G.T (fun x => cf n ((effectiveAt G Q U x).value (tangent U x))) ∧
    (∫ x in 0..G.T, cf n ((effectiveAt G Q U x).value (tangent U x))) = 0

/-- Full sequence convergence at every fixed order, including the
unprojected microscopic velocity. -/
structure Limits (J : Finite G) (U P V : ℝ → Motion) : Prop where
  displacement : ∀ h, Matches G (fun n i => J.u n i h) (fun x => U x h)
  momentum : ∀ h, Matches G (fun n i => J.p n i h) (fun x => P x h)
  velocity : ∀ h, Matches G (fun n i => J.velocity n i h) (fun x => V x h)

theorem Grid.avg_series (G : Grid) (V : ℝ → Motion) (x : ℝ) :
    G.avg (fun y => series (V y)) x = series (fun h => G.proj (fun y => V y h) x) := by
  apply PowerSeries.ext
  intro n
  rw [← show cf n = PowerSeries.coeff (R := ℝ) n from rfl, G.coeff_avg]
  cases n with
  | zero => simp [cf, PowerSeries.coeff_zero_eq_constantCoeff_apply, Grid.proj]
  | succ h => simp

theorem tangent_eq_avg (U V : ℝ → Motion)
    (hd : ∀ h x, HasDerivAt (fun y => U y h) (G.proj (fun y => V y h) x) x) (x : ℝ) :
    tangent U x = G.avg (fun y => series (V y)) x := by
  rw [G.avg_series]
  exact congrArg series (funext fun h => (hd h x).deriv)

namespace Finite
variable {Q : ℝ → Motion → Quadratic}

/-- Limit in Lemma 4.2 with the square template specified on test jets.
This includes all three limits and the effective equations, with the same
choice of lower coefficients in every truncation. -/
theorem passage (J : Finite G) (hs : Sampling G) (hl : Primitive G)
    (hj : J.Stationary) (hc : TaylorLimit G J.L M) (ht : Template M Q) :
    ∃ U P V, Limits J U P V ∧ Solution G Q U P := by
  obtain ⟨z, hz⟩ := J.all_degrees hs hl hj hc ht.positive
  let U : ℝ → Motion := fun x h => (z h).U x
  let P : ℝ → Motion := fun x h => (z h).P x
  let V : ℝ → Motion := fun x h => (z h).V x
  have hlow (h : ℕ) (y : ℝ) (A : Edge) :
      lower A h (J.pastU (h := h) (fun j _ => z j) y) (J.pastV (h := h) (fun j _ => z j) y) =
        lower A h (U y) (V y) := by
    apply lower_congr
    · intro j hj
      simp only [pastU, dite_eq_left hj, U]
    · intro j hj
      simp only [pastV, dite_eq_left hj, V]
  have he (x : ℝ) : series (P x) = (Q x (U x)).momentum (series (V x)) := by
    rw [ht.momentum]
    refine congrArg series (funext fun h => ?_)
    exact ((hz h).momentum x).trans (congrArg (_ + ·) (hlow h x _))
  have hvel (x : ℝ) : tangent U x = G.avg (fun y => series (V y)) x :=
    tangent_eq_avg U V (fun h => (hz h).position) x
  have hstep (x : ℝ) (j : ℕ) : U (x + j * G.T) = U x ∧ P (x + j * G.T) = P x :=
    ⟨funext fun h => (z h).regU.per.nat_mul j x, funext fun h => (z h).regP.per.nat_mul j x⟩
  have hom (x : ℝ) :=
    G.homogenize (Q := fun y => Q y (U x)) (fun y => ht.valid y (U x))
      (fun y => series (V y)) (series (P x)) x (fun j _ => by
        simpa only [(hstep x j).1, (hstep x j).2] using he (x + j * G.T))
  have fixU (x : ℝ) (F : Quadratic → Series → Series) :
      G.avg (fun y => F (Q y (U x)) (series (V y))) x =
      G.avg (fun y => F (Q y (U y)) (series (V y))) x := by
    unfold Grid.avg
    congr 1
    exact sum_congr rfl fun j _ => by simp only [(hstep x j).1]
  refine ⟨U, P, V, ⟨fun h => (z h).pos, fun h => (z h).mom, fun h => (z h).vel⟩,
    ⟨fun h => (z h).regU, fun h => (z h).regP, fun h => (z h).zero, ?_, ?_, ?_⟩⟩
  · intro x
    rw [hvel]
    exact (hom x).1
  · intro x
    rw [hvel, effectiveAt, (hom x).2.1, fixU x Quadratic.force]
    simp_rw [ht.force]
    refine tangent_eq_avg P (fun y h => lower (Edge.force (M y)) h (U y) (V y)) ?_ x
    intro h y
    have hh := (hz h).balance y
    simp_rw [hlow] at hh
    exact hh
  · intro n
    have ha (x : ℝ) : (effectiveAt G Q U x).value (tangent U x) =
        series (fun h => G.proj (fun y => lower (M y) h (U y) (V y)) x) := by
      rw [hvel, effectiveAt, (hom x).2.2, fixU x Quadratic.value]
      simp_rw [ht.value]
      exact G.avg_series (fun y h => lower (M y) h (U y) (V y)) x
    simp_rw [ha]
    cases n with
    | zero =>
      simp only [cf, PowerSeries.coeff_zero_eq_constantCoeff_apply, const_series]
      exact ⟨⟨fun _ => analyticAt_const, fun _ => rfl⟩, by simp⟩
    | succ h =>
      have hh := (hz h).value
      simp_rw [hlow] at hh
      simp only [cf_series]
      refine ⟨G.reg_proj ?_, hh⟩
      exact (hc.eval (u := J.u) (v := J.velocity) (U := U) (V := V) (h := h)
        (fun j _ => (z j).pos) (fun j _ => (z j).vel)).reg

end Finite


/-! ## Substitution and differentiation of the raw Taylor template -/

namespace Substitution
open PowerSeries

theorem cf_poly (u : Motion) (A : Bi) {n m : ℕ} (hn : n < m) :
    cf n (plug u A) = cf n ((trunc m A).eval (series u)) := by
  rw [cf_plug, ← Polynomial.eval₂_id, eval₂_trunc_eq_sum_range, map_sum]
  refine sum_subset (range_mono hn) (fun j _ hj => ?_)
  have hj' : n < j := by simp only [mem_range] at hj; omega
  refine (X_pow_dvd_iff (n := j)).mp ?_ n hj'
  exact dvd_mul_of_dvd_right (pow_dvd_pow_of_dvd (X_dvd_iff.mpr (const_series u)) j) _

theorem plug_poly (u : Motion) (p : Polynomial Series) :
    plug u (p : Bi) = p.eval (series u) := by
  apply PowerSeries.ext
  intro n
  change cf n _ = _
  rw [cf_poly u _ (show n < n + p.natDegree + 1 by omega),
    trunc_coe_eq_self (by omega)]

@[simp] theorem plug_C (u : Motion) (r : Series) : plug u (C r) = r := by
  rw [← Polynomial.coe_C, plug_poly, Polynomial.eval_C]

theorem plug_mul (u : Motion) (A B : Bi) :
    plug u (A*B) = plug u A * plug u B := by
  apply PowerSeries.ext
  intro n
  let m := n+1
  have hh : n < m := Nat.lt_succ_self _
  have htr : trunc m (plug u A * plug u B) =
      trunc m (((trunc m A).eval (series u)) * ((trunc m B).eval (series u))) := by
    ext j
    rw [coeff_trunc, coeff_trunc]
    split
    next hj =>
      rw [coeff_mul, coeff_mul]
      exact sum_congr rfl fun k hk => congrArg₂ (· * ·)
        (cf_poly u A (Finset.HasAntidiagonal.antidiagonal.fst_le hk |>.trans_lt hj))
        (cf_poly u B (Finset.HasAntidiagonal.antidiagonal.snd_le hk |>.trans_lt hj))
    next => rfl
  have hh' := congrArg (fun p : Polynomial ℝ => p.coeff n) htr
  simp only [coeff_trunc, ite_eq_left hh] at hh'
  rw [← Polynomial.eval_mul, ← plug_poly] at hh'
  rw [hh']
  change cf n _ = cf n _
  rw [cf_poly u _ hh, cf_poly u _ hh, Polynomial.coe_mul, trunc_trunc_mul_trunc]

theorem plug_add (u : Motion) (A B : Bi) :
    plug u (A+B) = plug u A + plug u B := by
  apply PowerSeries.ext
  intro n
  change cf n _ = cf n _
  rw [map_add, cf_plug, cf_plug, cf_plug]
  simp only [map_add, add_mul, sum_add_distrib]

def subHom (u : Motion) : Bi →+* Series where
  toFun := plug u
  map_mul' := plug_mul u
  map_add' := plug_add u
  map_zero' := by simpa only [map_zero] using plug_C u 0
  map_one' := by simpa only [map_one] using plug_C u 1

@[simp] theorem subHom_C (u : Motion) (r : Series) : subHom u (C r) = r := plug_C u r

@[simp] theorem subHom_X (u : Motion) : subHom u X = series u := by
  change plug u X = _
  rw [← Polynomial.coe_X, plug_poly, Polynomial.eval_X]

end Substitution


namespace Substitution
open PowerSeries

def tail (A : Bi) : Bi := PowerSeries.mk fun j => col (j+1) A

theorem plug_split (u : Motion) (A : Bi) :
    plug u A = series u * plug u (tail A) + col 0 A := by
  have e : A = X * tail A + C (col 0 A) := by
    rw [col, coeff_zero_eq_constantCoeff_apply]
    exact eq_X_mul_shift_add_const _
  exact (congrArg (subHom u) e).trans (by rw [map_add, map_mul, subHom_X, subHom_C]; rfl)

theorem cf0_series (u : Motion) : cf 0 (series u) = 0 := by
  rw [cf, coeff_zero_eq_constantCoeff_apply, const_series]

theorem cut_eq (u : Motion) {j h : ℕ} (hj : j ≤ h) :
    cf j (series u) = cf j (series (cut h u)) := by
  cases j with
  | zero => rw [cf0_series, cf0_series]
  | succ j => simp [cut, show j < h by omega]

/-- Terms below the current degree are independent of its coefficient. -/
theorem plug_prefix (u : Motion) {h : ℕ} (A B : Bi)
    (he : ∀ a j, j ≤ h → cf j (col a A) = cf j (col a B)) {j : ℕ} (hj : j ≤ h) :
    cf j (plug u A) = cf j (plug (cut h u) B) := by
  induction j using Nat.strongRecOn generalizing A B with
  | ind j ih =>
    rw [plug_split u A, plug_split (cut h u) B, map_add, map_add, he 0 j hj]
    congr 1
    rw [cf, coeff_mul, coeff_mul]
    refine sum_congr rfl fun k hk => ?_
    have hk' := Finset.HasAntidiagonal.mem_antidiagonal.mp hk
    cases hz : k.1 with
    | zero => simp [coeff_zero_eq_constantCoeff_apply]
    | succ l =>
      have ht : ∀ a t, t ≤ h → cf t (col a (tail A)) = cf t (col a (tail B)) := by
        intro a t h'
        simp only [tail, col, coeff_mk]
        exact he (a+1) t h'
      exact congrArg₂ (· * ·) (cut_eq u (by omega)) (ih k.2 (by omega)
        (tail A) (tail B) ht (by omega))

theorem plug_delta (u : Motion) {h : ℕ} (A B : Bi)
    (he : ∀ a j, j ≤ h → cf j (col a A) = cf j (col a B)) :
    cf (h+1) (plug u A) - cf (h+1) (plug (cut h u) B) =
      u h * constantCoeff (col 1 A) + (cf (h+1) (col 0 A) - cf (h+1) (col 0 B)) := by
  rw [plug_split u A, plug_split (cut h u) B, map_add, map_add, add_sub_add_comm]
  congr 1
  rw [cf, coeff_mul, coeff_mul, ← sum_sub_distrib, sum_eq_single_of_mem (h+1,0) (by simp)]
  · simp only [← show cf (h+1) = coeff (R := ℝ) (h+1) from rfl, cf_series,
      coeff_zero_eq_constantCoeff_apply, cc_plug, cut, lt_self_iff_false, ite_false,
      zero_mul, sub_zero, tail, col, coeff_mk, zero_add]
  · intro k hk hkne
    have hk' := Finset.HasAntidiagonal.mem_antidiagonal.mp hk
    apply sub_eq_zero.mpr
    by_cases hz : k.1 = 0
    · simp [hz, coeff_zero_eq_constantCoeff_apply]
    have hlt : k.1 ≤ h := by
      by_contra! h'
      exact hkne (Prod.ext (by omega) (by omega))
    have ht : ∀ a t, t ≤ h → cf t (col a (tail A)) = cf t (col a (tail B)) := by
      intro a t h'
      simp only [tail, col, coeff_mk]
      exact he (a+1) t h'
    exact congrArg₂ (· * ·) (cut_eq u hlt) (plug_prefix u _ _ ht (by omega))

theorem raw_cc (A : Edge) (u v : Motion) :
    constantCoeff (raw A u v) = A 0 0 0 := by
  simp only [raw, cc_plug, col, coeff_mk, slice, constantCoeff_mk]

/-- Exact extraction, valid for a general trivariate jet. -/
theorem raw_coeff (A : Edge) (u v : Motion) (h : ℕ) :
    cf (h+1) (raw A u v) = lower A h u v + u h * A 1 0 0 + v h * A 0 1 0 := by
  let F := fun w : Motion => (PowerSeries.mk fun b => plug w (slice A b) : Bi)
  have hd := plug_delta (h := h) v (F u) (F (cut h u)) (by
    intro a j hj
    simp only [F, col, coeff_mk]
    exact plug_prefix u _ _ (fun _ _ _ => rfl) hj)
  have ha := plug_delta (h := h) u (slice A 0) (slice A 0) (fun _ _ _ => rfl)
  simp only [F, col, coeff_mk, cc_plug] at hd
  simp only [slice, col, coeff_mk, constantCoeff_mk, sub_self, add_zero] at ha hd
  unfold lower raw slice
  linarith only [hd, ha]

end Substitution


open Substitution

/-- Extraction of the three edge series. In particular, the entire linear
part in the new degree is *computed* from the base condition. -/
theorem Edge.Base.expand {A : Edge} (ha : Edge.Base A) (u v : Motion) :
    raw A u v = series (fun h => lower A h u v) ∧
    raw (Edge.mom A) u v = series (fun h => Edge.stiff A * v h + lower (Edge.mom A) h u v) ∧
    raw (Edge.force A) u v = series (fun h => lower (Edge.force A) h u v) := by
  have h0 (a) := ha.2 a 0 (by decide)
  have h1 (a) := ha.2 a 1 (by decide)
  refine ⟨?_, ?_, ?_⟩ <;> apply PowerSeries.ext <;> intro j <;> change cf j _ = cf j _
  all_goals cases j
  all_goals first
    | solve | simp [cf, PowerSeries.coeff_zero_eq_constantCoeff_apply, raw_cc,
        Edge.mom, Edge.force, h0, h1]
    | rw [raw_coeff, cf_series]
      simp only [Edge.mom, Edge.force, Edge.stiff, Nat.cast_zero, Nat.cast_one,
        zero_add, h0, h1, mul_zero, add_zero]
  ring

/-- The finite equations use displacement and momentum only through the
tested degree. Higher edge coefficients can enter through differentiation.
The anchor condition is a limit for each fixed degree. -/
structure ScaledStationary {G : Grid} (J : Finite G) : Prop where
  base : ∀ n i, Edge.Base (J.L n i)
  tested : Tendsto J.N atTop atTop
  anchor : ∀ h, Tendsto (fun n => J.u n 0 h) atTop (𝓝 0)
  momentum : ∀ n h, h < J.N n → ∀ i,
    J.p n i h = cf (h+1) (raw (Edge.mom (J.L n i)) (J.u n i) (J.velocity n i))
  balance : ∀ n h, h < J.N n → ∀ i, G.bwd (fun m j => J.p m j h) n i =
    cf (h+1) (raw (Edge.force (J.L n i)) (J.u n i) (J.velocity n i))
  value : ∀ n h, h < J.N n → G.mean (fun m j =>
    cf (h+1) (raw (J.L m j) (J.u m j) (J.velocity m j))) n = 0

theorem ScaledStationary.expand {J : Finite G} (h : ScaledStationary J) : J.Stationary := by
  refine ⟨h.base, h.tested, h.anchor, ?_, ?_, ?_⟩
  · intro n k hk i
    rw [h.momentum n k hk i, ((h.base n i).expand _ _).2.1, cf_series]
    rfl
  · intro n k hk i
    rw [h.balance n k hk i, ((h.base n i).expand _ _).2.2, cf_series]
    rfl
  · intro n k hk
    have hz := h.value n k hk
    have e (m) (i : G.Site m) := ((h.base m i).expand (J.u m i) (J.velocity m i)).1
    simp_rw [e, cf_series] at hz
    exact hz

namespace Substitution
open PowerSeries

theorem slice_force (A : Edge) (b : ℕ) :
    slice (Edge.force A) b = -derivative (slice A b) := by
  apply PowerSeries.ext
  intro a
  apply PowerSeries.ext
  intro c
  simp only [slice, coeff_mk, Edge.force, map_neg, coeff_derivative, mul_add,
    mul_one, map_add, coeff_mul_natCast]
  ring

theorem slice_mom (A : Edge) (b : ℕ) :
    slice (Edge.mom A) b = -((b+1) • (slice A (b+1))) := by
  apply PowerSeries.ext
  intro a
  apply PowerSeries.ext
  intro c
  simp only [slice, coeff_mk, Edge.mom, map_neg, map_nsmul]
  rw [nsmul_eq_mul]
  push_cast
  ring

theorem quadratic_eval (A : Edge) (ht : ∀ j, slice A (j+3) = 0) (u v : Motion) :
    raw A u v = subHom u (slice A 0) + subHom u (slice A 1) * series v +
      subHom u (slice A 2) * series v ^ 2 := by
  let D : Bi := PowerSeries.mk fun b => plug u (slice A b)
  have hz : tail (tail (tail D)) = 0 := by
    apply PowerSeries.ext
    intro j
    simp only [tail, D, col, coeff_mk, ht, map_zero]
    exact (subHom u).map_zero
  change plug v D = _
  rw [plug_split v D, plug_split v (tail D), plug_split v (tail (tail D)), hz,
    show plug v 0 = 0 from (subHom v).map_zero]
  simp only [tail, D, col, coeff_mk, zero_add, mul_zero]
  change series v * (series v * subHom u (slice A 2) + subHom u (slice A 1)) +
    subHom u (slice A 0) = _
  ring

end Substitution

/-- Bivariate jets in (u,r) of k(x+u), b(x+u,u,r), P(x+u,u,r).
By using the shifted phase already here the formal derivative is ∂ξ+∂u. -/
structure Square where
  K : Bi
  B : Bi
  R : Bi

namespace Square
open PowerSeries

variable (q : Square)

def atZero (A : Bi) : Series := PowerSeries.map (constantCoeff (R := ℝ)) A

structure Base : Prop where
  pos : 0 < constantCoeff (constantCoeff q.K)
  drift : atZero q.B = 0
  potential : atZero q.R = 0

/-- Expansion of the square in the fast velocity. -/
def part : ℕ → Bi
  | 0 => q.R - C Quadratic.half * q.K * q.B^2
  | 1 => q.K * q.B
  | 2 => -(C Quadratic.half * q.K)
  | _ + 3 => 0

def edge : Edge := fun a b c => cf c (col a (q.part b))

def evaluate (u : Motion) : Quadratic where
  K := subHom u q.K
  Ku := subHom u (derivative q.K)
  B := subHom u q.B
  Bu := subHom u (derivative q.B)
  R := subHom u q.R
  Ru := subHom u (derivative q.R)

theorem slices (b : ℕ) : slice q.edge b = q.part b := by
  apply PowerSeries.ext
  intro a
  apply PowerSeries.ext
  intro c
  simp only [slice, coeff_mk, edge, col, cf]

theorem half_double : Quadratic.half * 2 = 1 := by
  unfold Quadratic.half
  rw [← map_ofNat (C (R := ℝ)) 2, ← map_mul]
  norm_num

theorem value (u v : Motion) :
    raw q.edge u v = (q.evaluate u).value (series v) := by
  rw [quadratic_eval _ (fun j => by rw [slices, part])]
  simp only [slices, part, map_sub, map_mul, map_pow, map_neg, subHom_C, Quadratic.value,
    evaluate]
  linear_combination -(subHom u q.K * subHom u q.B * series v) * half_double

theorem momentum (u v : Motion) :
    raw (Edge.mom q.edge) u v = (q.evaluate u).momentum (series v) := by
  have ht (j) : slice (Edge.mom q.edge) (j+3) = 0 := by
    rw [slice_mom, slices, show j + 3 + 1 = (j + 1) + 3 by omega, part, smul_zero, neg_zero]
  rw [quadratic_eval _ ht]
  simp only [slice_mom, slices, part, map_neg, map_nsmul, map_mul,
    subHom_C, Quadratic.momentum, evaluate, map_zero, smul_zero, neg_zero, zero_mul]
  simp only [nsmul_eq_mul]
  push_cast
  linear_combination (subHom u q.K * series v) * half_double

theorem force (u v : Motion) :
    raw (Edge.force q.edge) u v = (q.evaluate u).force (series v) := by
  have ht (j) : slice (Edge.force q.edge) (j+3) = 0 := by
    rw [slice_force, slices, part, map_zero, neg_zero]
  rw [quadratic_eval _ ht]
  simp only [slice_force, slices, part, pow_two, map_neg, map_sub, Derivation.leibniz,
    derivative_C, smul_eq_mul, map_mul, subHom_C, map_add, map_zero,
    Quadratic.force, Quadratic.momentum, evaluate]
  linear_combination (subHom u q.K * subHom u (derivative q.B) * subHom u q.B +
    subHom u q.B * subHom u (derivative q.K) * series v) * half_double

end Square


namespace Square
open PowerSeries

theorem stiff (q : Square) : Edge.stiff q.edge = constantCoeff (constantCoeff q.K) := by
  simp only [Edge.stiff, edge, cf, col, part, coeff_zero_eq_constantCoeff_apply,
    map_neg, map_mul, constantCoeff_C, Quadratic.half]
  ring

theorem Base.edge_base {q : Square} (hq : q.Base) : Edge.Base q.edge := by
  refine ⟨by rw [stiff]; exact hq.pos, fun a b hb => ?_⟩
  have h : atZero (q.part b) = 0 := by
    have he := hq.drift
    have hp := hq.potential
    unfold atZero at he hp ⊢
    interval_cases b <;> simp [part, he, hp]
  rw [edge, cf, coeff_zero_eq_constantCoeff_apply, col, ← coeff_map]
  exact (congrArg (coeff a) h).trans (map_zero _)

theorem Base.valid {q : Square} (hq : q.Base) (u : Motion) : (q.evaluate u).valid := by
  change 0 < constantCoeff (plug u q.K)
  rw [cc_plug, col, coeff_zero_eq_constantCoeff_apply]
  exact hq.pos

/-- The derivative and composition identities of the limiting square require
only positivity and the absence of drift and potential at r=0. -/
theorem template {q : ℝ → Square} (hb : ∀ x, (q x).Base) :
    Template (fun x => (q x).edge) (fun x => (q x).evaluate) where
  positive x := (hb x).edge_base.1
  valid x := (hb x).valid
  momentum x u v := ((q x).momentum u v).symm.trans ((hb x).edge_base.expand u v).2.1
  force x u v := ((q x).force u v).symm.trans ((hb x).edge_base.expand u v).2.2
  value x u v := ((q x).value u v).symm.trans ((hb x).edge_base.expand u v).1

end Square

/-- Lemma 4.2 for arbitrary formal Taylor data. No identities on test
curves are required as hypotheses. -/
theorem scaled_passage {J : Finite G} {q : ℝ → Square}
    (hs : Sampling G) (hl : Primitive G) (hj : ScaledStationary J)
    (hc : TaylorLimit G J.L (fun x => (q x).edge)) (hb : ∀ x, (q x).Base) :
    ∃ U P V, Limits J U P V ∧ Solution G (fun x => (q x).evaluate) U P :=
  J.passage hs hl hj.expand hc (Square.template hb)


/-! ## Real edges and the effective integrand -/

/-- Normalized Taylor coefficient at zero. -/
def tcoef (f : ℝ → ℝ) (n : ℕ) := iteratedDeriv n f 0 / (n.factorial : ℝ)

/-- Variables ordered as phase, excess, amplitude, step. -/
abbrev Lagrangian := ℝ → ℝ → ℝ → ℝ → ℝ

def divided (G : Grid) (L : Lagrangian) (β lam : ℝ) (n : ℕ) (x u v r : ℝ) :=
  L (x + u) (G.ν n * v) (G.ν n ^ β * r * Real.exp (lam * u)) (G.t n) / G.ν n ^ 2

def edgeJet (F : ℝ → ℝ → ℝ → ℝ) : Edge := fun a b c =>
  tcoef (fun u => tcoef (fun r => tcoef (fun v => F u v r) b) c) a

def scaledJets (G : Grid) (L : Lagrangian) (β lam : ℝ) : Family G Edge :=
  fun n i => edgeJet (divided G L β lam n (G.phase n i))

/-- The shift x ↦ x+u has not yet been made in these input functions. -/
structure Model where
  k : ℝ → ℝ
  b : ℝ → ℝ → ℝ → ℝ
  pot : ℝ → ℝ → ℝ → ℝ

def Model.integrand (m : Model) (x u v r : ℝ) :=
  -(1/((2 : ℕ) : ℝ)) * m.k (x+u) * (v - m.b (x+u) u r)^2 + m.pot (x+u) u r

def Model.averaged (m : Model) (G : Grid) : Model where
  k x := (G.proj (fun y => (m.k y)⁻¹) x)⁻¹
  b x u r := G.proj (fun y => m.b y u r) x
  pot x u r := G.proj (fun y => m.pot y u r) x

/-- Equation (effective), including the harmonic stiffness. -/
def effectiveIntegrand (G : Grid) (m : Model) := (m.averaged G).integrand

namespace Taylor
open PowerSeries

def jet (f : ℝ → ℝ) : Series := PowerSeries.mk (tcoef f)
def stiff (f : ℝ → ℝ) : Bi := PowerSeries.map C (jet f)
def bi (f : ℝ → ℝ → ℝ) : Bi :=
  PowerSeries.mk fun a => PowerSeries.mk fun c => tcoef (fun u => tcoef (f u) c) a

theorem jet_one : jet (fun _ => 1) = 1 := by
  apply PowerSeries.ext
  intro n
  by_cases hn : n = 0
  · simp [jet, tcoef, hn]
  · simp [jet, tcoef, iteratedDeriv_const, hn, coeff_one]

theorem jet_mul {f g : ℝ → ℝ} (hf : AnalyticAt ℝ f 0) (hg : AnalyticAt ℝ g 0) :
    jet (fun t => f t * g t) = jet f * jet g := by
  apply PowerSeries.ext
  intro n
  rw [coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  simp only [jet, coeff_mk, tcoef, iteratedDeriv_fun_mul hf.contDiffAt hg.contDiffAt, sum_div]
  refine sum_congr rfl fun j hj => ?_
  have h : j ≤ n := by simpa using mem_range.mp hj
  have e : (n.choose j : ℝ) * j.factorial * (n-j).factorial = n.factorial := by
    exact_mod_cast Nat.choose_mul_factorial_mul_factorial h
  have hj' : (0 : ℝ) < (j.factorial : ℝ) := by positivity
  have hd : (0 : ℝ) < ((n-j).factorial : ℝ) := by positivity
  have hn : (0 : ℝ) < (n.factorial : ℝ) := by positivity
  field_simp
  rw [← e]
  ring

theorem reciprocal {f : ℝ → ℝ} (hf : AnalyticAt ℝ f 0) (hn : f 0 ≠ 0) :
    stiff f * stiff (fun u => (f u)⁻¹) = 1 := by
  have h : jet (fun t => f t * (f t)⁻¹) = jet (fun _ => 1) := by
    have he : (fun t => f t * (f t)⁻¹) =ᶠ[𝓝 0] (fun _ => 1) :=
      (hf.continuousAt.eventually_ne hn).mono fun t ht => mul_inv_cancel₀ ht
    apply PowerSeries.ext
    intro n
    simp only [jet, coeff_mk, tcoef, he.iteratedDeriv_eq n]
  rw [jet_mul (g := fun t => (f t)⁻¹) hf (hf.inv hn), jet_one] at h
  rw [stiff, stiff, ← map_mul, h, map_one]

theorem bi_zero {f : ℝ → ℝ → ℝ} (hz : ∀ᶠ u in 𝓝 0, f u 0 = 0) :
    Square.atZero (bi f) = 0 := by
  have he : (fun u => tcoef (f u) 0) =ᶠ[𝓝 0] fun _ => 0 := by
    filter_upwards [hz] with u hu
    simp [tcoef, hu]
  apply PowerSeries.ext
  intro n
  simp only [Square.atZero, bi, coeff_map, coeff_mk, constantCoeff_mk, map_zero]
  rw [tcoef, he.iteratedDeriv_eq n]
  simp

/-- Sufficient separate regularity for the projection of Taylor coefficients.
Only germs at the origin in the two variables are used. -/
structure Smooth (f : ℝ → ℝ → ℝ) : Prop where
  inR : ∀ᶠ u in 𝓝 0, AnalyticAt ℝ (f u) 0
  inU : ∀ c, AnalyticAt ℝ (fun u => tcoef (f u) c) 0

def avgBi (G : Grid) (F : ℝ → Bi) (x : ℝ) : Bi :=
  C (C (G.q₀ : ℝ)⁻¹) * ∑ j ∈ range G.q₀, F (x + j * G.T)

theorem coef_proj {F : ℝ → ℝ → ℝ} (x : ℝ) (n : ℕ)
    (hF : ∀ j ∈ range G.q₀, AnalyticAt ℝ (F (x + j * G.T)) 0) :
    tcoef (fun u => G.proj (fun y => F y u) x) n =
      G.proj (fun y => tcoef (F y) n) x := by
  have hh : ∀ j ∈ range G.q₀, ContDiffAt ℝ n (F (x + j * G.T)) 0 :=
    fun j hj => (hF j hj).contDiffAt
  simp only [Grid.proj, tcoef, div_eq_mul_inv, iteratedDeriv_mul_const_field,
    iteratedDeriv_fun_sum hh, ← sum_mul]
  ring

theorem avgBi_coeff (G : Grid) (F : ℝ → Bi) (x : ℝ) (a c : ℕ) :
    cf c (col a (avgBi G F x)) = G.proj (fun y => cf c (col a (F y))) x := by
  simp only [avgBi, cf, col, coeff_C_mul, map_sum, Grid.proj, div_eq_mul_inv]
  rw [mul_comm]

theorem project_bi {F : ℝ → ℝ → ℝ → ℝ} (hF : ∀ y, Smooth (F y)) (x : ℝ) :
    bi (fun u r => G.proj (fun y => F y u r) x) =
      avgBi G (fun y => bi (F y)) x := by
  apply PowerSeries.ext
  intro a
  apply PowerSeries.ext
  intro c
  change cf c (col a _) = cf c (col a _)
  rw [avgBi_coeff]
  have he : (fun u => tcoef (fun r => G.proj (fun y => F y u r) x) c) =ᶠ[𝓝 0]
      (fun u => G.proj (fun y => tcoef (F y u) c) x) := by
    have hh : ∀ᶠ u in 𝓝 0, ∀ j ∈ range G.q₀, AnalyticAt ℝ (F (x + j * G.T) u) 0 :=
      (Filter.eventually_all_finset _).mpr fun j _ => (hF _).inR
    exact hh.mono fun u hu => coef_proj (G := G) (F := fun y => F y u) x c hu
  simp only [cf, col, bi, coeff_mk]
  refine Eq.trans ?_ (coef_proj (G := G) (F := fun y u => tcoef (F y u) c) x a
    (fun _ _ => (hF _).inU c))
  exact congrArg (· / (a.factorial : ℝ)) (he.iteratedDeriv_eq a)

theorem project_stiff {F : ℝ → ℝ → ℝ} (hF : ∀ y, AnalyticAt ℝ (F y) 0) (x : ℝ) :
    stiff (fun u => G.proj (fun y => F y u) x) = avgBi G (fun y => stiff (F y)) x := by
  apply PowerSeries.ext
  intro a
  simp only [stiff, jet, avgBi, coeff_C_mul, map_sum, coeff_map, coeff_mk]
  rw [coef_proj (G := G) x a (fun j _ => hF _)]
  rw [Grid.proj, div_eq_mul_inv, mul_comm, map_mul, map_sum]

end Taylor


namespace Taylor
open PowerSeries

theorem sub_avg (G : Grid) (F : ℝ → Bi) (x : ℝ) (u : Motion) :
    subHom u (avgBi G F x) = G.avg (fun y => subHom u (F y)) x := by
  simp only [avgBi, Grid.avg, map_mul, map_sum, subHom_C]

theorem sub_davg (G : Grid) (F : ℝ → Bi) (x : ℝ) (u : Motion) :
    subHom u (derivative (avgBi G F x)) =
      G.avg (fun y => subHom u (derivative (F y))) x := by
  simp only [avgBi, Grid.avg, Derivation.leibniz, derivative_C, map_sum,
    smul_eq_mul, mul_zero, add_zero, map_mul, subHom_C]

/-- Formal derivative of the reciprocal after substitution. -/
theorem sub_reciprocal {A D : Bi} (he : A * D = 1) (u : Motion)
    (hp : 0 < constantCoeff (subHom u A)) :
    subHom u D = (subHom u A)⁻¹ ∧
    subHom u (derivative D) = -(subHom u (derivative A) * ((subHom u A)⁻¹)^2) := by
  have h := congrArg (subHom u) he
  rw [map_mul, map_one] at h
  have h' := congrArg (fun T => subHom u (derivative T)) he
  simp only [Derivation.leibniz, smul_eq_mul, map_add, map_mul, derivative_one, map_zero] at h'
  have hi := PowerSeries.inv_mul_cancel (subHom u A) hp.ne'
  have hd : subHom u D = (subHom u A)⁻¹ := by
    linear_combination (subHom u A)⁻¹ * h - subHom u D * hi
  rw [hd] at h'
  refine ⟨hd, ?_⟩
  linear_combination (subHom u A)⁻¹ * h' - subHom u (derivative D) * hi

theorem cc_stiff (f : ℝ → ℝ) : constantCoeff (constantCoeff (stiff f)) = f 0 := by
  rw [stiff, ← coeff_zero_eq_constantCoeff_apply (map C (jet f)), coeff_map, constantCoeff_C]
  simp [jet, tcoef]

end Taylor

namespace Model
open Taylor PowerSeries

variable (m : Model)

def K (x u : ℝ) := m.k (x+u)
def W (x u : ℝ) := (m.K x u)⁻¹
def B (x u r : ℝ) := m.b (x+u) u r
def R (x u r : ℝ) := m.pot (x+u) u r

def square (x : ℝ) : Square := ⟨stiff (m.K x), bi (m.B x), bi (m.R x)⟩

/-- Only the following germ properties of the data are used. -/
structure Hypotheses : Prop where
  positive : ∀ x, 0 < m.k x
  analytic : ∀ x, AnalyticAt ℝ (m.K x) 0
  drift : ∀ x, Smooth (m.B x)
  potential : ∀ x, Smooth (m.R x)
  drift_zero : ∀ x, ∀ᶠ u in 𝓝 0, m.B x u 0 = 0
  potential_zero : ∀ x, ∀ᶠ u in 𝓝 0, m.R x u 0 = 0

theorem base (hm : m.Hypotheses) (x : ℝ) : (m.square x).Base := by
  refine ⟨?_, bi_zero (hm.drift_zero x), bi_zero (hm.potential_zero x)⟩
  rw [square, cc_stiff]
  exact hm.positive _

theorem coeff_inv (hm : m.Hypotheses) (x : ℝ) (u : Motion) :
    subHom u (stiff (m.W x)) = ((m.square x).evaluate u).W ∧
    subHom u (derivative (stiff (m.W x))) = ((m.square x).evaluate u).Wu :=
  sub_reciprocal (reciprocal (hm.analytic x) (hm.positive _).ne') u ((m.base hm x).valid u)

theorem proj_pos (G : Grid) (hm : m.Hypotheses) (x : ℝ) :
    0 < G.proj (fun y => (m.k y)⁻¹) x := by
  have h := G.hq
  exact div_pos (sum_pos (fun j _ => inv_pos.mpr (hm.positive _)) ⟨0,mem_range.mpr h⟩)
    (by positivity)

theorem averaged_positive (G : Grid) (hm : m.Hypotheses) (x : ℝ) :
    0 < (m.averaged G).k x := inv_pos.mpr (m.proj_pos G hm x)

theorem k_inverse (G : Grid) (hm : m.Hypotheses) (x : ℝ) :
    avgBi G (fun y => stiff (m.W y)) x * stiff ((m.averaged G).K x) = 1 := by
  have hw (y) : AnalyticAt ℝ (m.W y) 0 := (hm.analytic y).inv (hm.positive _).ne'
  let f := fun u => G.proj (fun y => m.W y u) x
  have ha : AnalyticAt ℝ f 0 := by
    unfold f Grid.proj
    simp only [div_eq_mul_inv]
    exact (Finset.analyticAt_fun_sum _ (fun j _ => hw _)).mul analyticAt_const
  have he : (m.averaged G).K x = fun u => (f u)⁻¹ := by
    funext u
    simp only [K, averaged, f, W, Grid.proj, add_right_comm x u]
  have hpos : 0 < f 0 := by
    simpa only [f, W, K, add_zero] using m.proj_pos G hm x
  rw [he, ← project_stiff hw]
  exact reciprocal ha hpos.ne'

theorem sq_effective (G : Grid) (hm : m.Hypotheses) (x : ℝ) (u : Motion) :
    ((m.averaged G).square x).evaluate u =
      G.effective (fun y => (m.square y).evaluate u) x := by
  have hb : (m.averaged G).B x = fun a r => G.proj (fun y => m.B y a r) x := by
    funext a r
    simp only [averaged, B, Grid.proj, add_right_comm x a]
  have hr : (m.averaged G).R x = fun a r => G.proj (fun y => m.R y a r) x := by
    funext a r
    simp only [averaged, R, Grid.proj, add_right_comm x a]
  have hw := fun y => (m.coeff_inv hm y u).1
  have hd := fun y => (m.coeff_inv hm y u).2
  have hp : 0 < constantCoeff (subHom u (avgBi G (fun y => stiff (m.W y)) x)) := by
    rw [sub_avg]
    simp_rw [hw]
    exact G.Wpos (fun y => (m.base hm y).valid u) x
  have hk := sub_reciprocal (m.k_inverse G hm x) u hp
  rw [sub_avg, sub_davg] at hk
  simp_rw [hw, hd] at hk
  have hB : bi ((m.averaged G).B x) = avgBi G (fun y => bi (m.B y)) x := by
    rw [hb]
    exact project_bi hm.drift x
  have hR : bi ((m.averaged G).R x) = avgBi G (fun y => bi (m.R y)) x := by
    rw [hr]
    exact project_bi hm.potential x
  simp only [square, Square.evaluate, hB, hR, sub_avg, sub_davg, Grid.effective]
  exact congrArg₂ (fun k ku => Quadratic.mk k ku _ _ _ _) hk.1 hk.2

end Model


namespace Taylor
open PowerSeries

theorem tcoef_mul {f g : ℝ → ℝ} (hf : AnalyticAt ℝ f 0) (hg : AnalyticAt ℝ g 0)
    (n : ℕ) : tcoef (fun t => f t * g t) n =
      ∑ j ∈ range (n+1), tcoef f j * tcoef g (n-j) := by
  have h := congrArg (cf n) (jet_mul hf hg)
  simpa only [cf, jet, coeff_mk, coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
    using h

theorem tcoef_congr {f g : ℝ → ℝ} (he : f =ᶠ[𝓝 0] g) (n : ℕ) :
    tcoef f n = tcoef g n := by
  simp only [tcoef, he.iteratedDeriv_eq]

variable {f g : ℝ → ℝ → ℝ}

theorem Smooth.product_coef (hf : Smooth f) (hg : Smooth g) (c : ℕ) :
    (fun u => tcoef (fun r => f u r * g u r) c) =ᶠ[𝓝 0]
    (fun u => ∑ j ∈ range (c+1), tcoef (f u) j * tcoef (g u) (c-j)) := by
  filter_upwards [hf.inR, hg.inR] with u hu hv using tcoef_mul hu hv c

theorem Smooth.product (hf : Smooth f) (hg : Smooth g) :
    Smooth (fun u r => f u r * g u r) := by
  constructor
  · filter_upwards [hf.inR, hg.inR] with u hu hv using hu.mul hv
  · intro c
    exact AnalyticAt.congr
      (Finset.analyticAt_fun_sum _ fun j _ => (hf.inU j).mul (hg.inU (c-j)))
      (hf.product_coef hg c).symm

theorem bi_mul (hf : Smooth f) (hg : Smooth g) :
    bi (fun u r => f u r * g u r) = bi f * bi g := by
  apply PowerSeries.ext
  intro a
  apply PowerSeries.ext
  intro c
  simp only [bi, coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, coeff_mk, map_sum]
  rw [tcoef_congr (hf.product_coef hg c), sum_comm]
  have ht : ∀ j ∈ range (c+1),
      ContDiffAt ℝ a (fun u => tcoef (f u) j * tcoef (g u) (c-j)) 0 :=
    fun j _ => ((hf.inU j).mul (hg.inU (c-j))).contDiffAt
  have he : tcoef (fun u => ∑ j ∈ range (c+1), tcoef (f u) j * tcoef (g u) (c-j)) a =
      ∑ j ∈ range (c+1), tcoef (fun u => tcoef (f u) j * tcoef (g u) (c-j)) a := by
    unfold tcoef at ht ⊢
    rw [iteratedDeriv_fun_sum ht, sum_div]
  rw [he]
  exact sum_congr rfl fun j _ => tcoef_mul (hf.inU _) (hg.inU _) a

theorem bi_sub (hf : Smooth f) (hg : Smooth g) :
    bi (fun u r => f u r - g u r) = bi f - bi g := by
  apply PowerSeries.ext
  intro a
  apply PowerSeries.ext
  intro c
  have he : (fun u => tcoef (fun r => f u r - g u r) c) =ᶠ[𝓝 0]
      (fun u => tcoef (f u) c - tcoef (g u) c) := by
    filter_upwards [hf.inR, hg.inR] with u hu hv
    unfold tcoef
    rw [iteratedDeriv_fun_sub hu.contDiffAt hv.contDiffAt, sub_div]
  simp only [bi, coeff_mk, map_sub]
  rw [tcoef_congr he, tcoef, iteratedDeriv_fun_sub (hf.inU c).contDiffAt
    (hg.inU c).contDiffAt, sub_div]
  rfl

theorem bi_const (c : ℝ) : bi (fun _ _ => c) = C (C c) := by
  apply PowerSeries.ext
  intro a
  apply PowerSeries.ext
  intro b
  by_cases ha : a = 0 <;> by_cases hb : b = 0 <;>
    simp [bi, tcoef, iteratedDeriv_const, coeff_C, ha, hb]

theorem smooth_stiff {k : ℝ → ℝ} (hk : AnalyticAt ℝ k 0) :
    Smooth (fun u _ => k u) := by
  refine ⟨Eventually.of_forall fun _ => analyticAt_const, fun c => ?_⟩
  by_cases hc : c = 0
  · simpa [hc, tcoef] using hk
  · simp only [tcoef, iteratedDeriv_const, ite_eq_right hc, zero_div]
    exact analyticAt_const

theorem bi_stiff (k : ℝ → ℝ) : bi (fun u _ => k u) = stiff k := by
  apply PowerSeries.ext
  intro a
  apply PowerSeries.ext
  intro c
  by_cases hc : c = 0
  · simp [hc, stiff, jet, bi, tcoef]
  · simp [stiff, jet, bi, tcoef, iteratedDeriv_const, coeff_C, hc]

theorem velocity_poly (k b p : ℝ) (j : ℕ) :
    tcoef (fun v => -(1/2)*k*(v-b)^2 + p) j =
      if j = 0 then p - (1/2)*k*b^2 else if j = 1 then k*b else
        if j = 2 then -((1/2)*k) else 0 := by
  have he : (fun v : ℝ => -(1/2)*k*(v-b)^2 + p) =
      (fun v : ℝ => (p - (1/2)*k*b^2) + (k*b)*v^1 + (-((1/2)*k))*v^2) := by
    ext v
    ring
  rw [he]
  unfold tcoef
  simp (disch := fun_prop) only [iteratedDeriv_fun_add, iteratedDeriv_const,
    iteratedDeriv_const_mul_field, iteratedDeriv_fun_pow_zero]
  match j with
  | 0 | 1 => norm_num [Nat.factorial]
  | 2 => norm_num [Nat.factorial]; ring
  | j+3 =>
    simp [show j+3 ≠ 1 by omega, show j+3 ≠ 2 by omega]

end Taylor

theorem Model.integrand_jet (m : Model) (hm : m.Hypotheses) (x : ℝ) :
    edgeJet (m.integrand x) = (m.square x).edge := by
  have hk := Taylor.smooth_stiff (hm.analytic x)
  have hb := hm.drift x
  have hr := hm.potential x
  have hh : Taylor.Smooth (fun _ _ => (1/2 : ℝ)) := Taylor.smooth_stiff analyticAt_const
  have hs (j) :
      Taylor.bi (fun u r => tcoef (fun v => m.integrand x u v r) j) = (m.square x).part j := by
    change Taylor.bi (fun u r => tcoef (fun v => -(1/2)*m.K x u*(v-m.B x u r)^2 +
      m.R x u r) j) = _
    simp_rw [Taylor.velocity_poly]
    match j with
    | 0 =>
      simp only [ite_true, pow_two]
      rw [Taylor.bi_sub hr ((hh.product hk).product (hb.product hb)),
        Taylor.bi_mul (hh.product hk) (hb.product hb), Taylor.bi_mul hh hk,
        Taylor.bi_mul hb hb, Taylor.bi_const, Taylor.bi_stiff]
      simp only [Model.square, Square.part, Quadratic.half, pow_two]
    | 1 =>
      norm_num
      rw [Taylor.bi_mul hk hb, Taylor.bi_stiff]
      rfl
    | 2 =>
      norm_num
      have hz : Taylor.Smooth (fun _ _ => (0 : ℝ)) := Taylor.smooth_stiff analyticAt_const
      have h := Taylor.bi_sub hz (hh.product hk)
      simp only [zero_sub, Taylor.bi_const, map_zero, Taylor.bi_mul hh hk, Taylor.bi_stiff] at h
      rw [Taylor.bi_stiff]
      exact h
    | j+3 =>
      simp only [show j+3 ≠ 0 by omega, show j+3 ≠ 1 by omega, show j+3 ≠ 2 by omega,
        ite_false, Taylor.bi_const, map_zero, Square.part]
  funext a b c
  unfold Square.edge
  rw [← hs b]
  simp only [cf, col, Taylor.bi, PowerSeries.coeff_mk, edgeJet]


theorem Taylor.smooth_proj {F : ℝ → ℝ → ℝ → ℝ} (hF : ∀ y, Taylor.Smooth (F y))
    (x : ℝ) : Taylor.Smooth (fun u r => G.proj (fun y => F y u r) x) := by
  have he : ∀ᶠ u in 𝓝 0, ∀ j ∈ range G.q₀, AnalyticAt ℝ (F (x + j * G.T) u) 0 :=
    (eventually_all_finset _).mpr fun j _ => (hF _).inR
  constructor
  · filter_upwards [he] with u hu
    simp only [Grid.proj, div_eq_mul_inv]
    exact (Finset.analyticAt_fun_sum _ hu).mul analyticAt_const
  · intro c
    have hh : AnalyticAt ℝ (fun u => G.proj (fun y => tcoef (F y u) c) x) 0 := by
      simp only [Grid.proj, div_eq_mul_inv]
      exact (Finset.analyticAt_fun_sum _ (fun j _ => (hF _).inU c)).mul analyticAt_const
    exact hh.congr (he.mono fun u hu =>
      (Taylor.coef_proj (G := G) (F := fun y => F y u) x c hu).symm)

theorem Model.averaged_hypotheses (m : Model) (G : Grid) (hm : m.Hypotheses) :
    (m.averaged G).Hypotheses := by
  have hb (x) : (m.averaged G).B x = fun a r => G.proj (fun y => m.B y a r) x := by
    funext a r
    simp only [averaged, B, Grid.proj, add_right_comm x a]
  have hr (x) : (m.averaged G).R x = fun a r => G.proj (fun y => m.R y a r) x := by
    funext a r
    simp only [averaged, R, Grid.proj, add_right_comm x a]
  refine ⟨m.averaged_positive G hm, ?_, ?_, ?_, ?_, ?_⟩
  · intro x
    have hw (y) : AnalyticAt ℝ (m.W y) 0 := (hm.analytic y).inv (hm.positive _).ne'
    have hp : 0 < G.proj (fun y => m.W y 0) x := by
      simpa only [W, K, add_zero] using m.proj_pos G hm x
    have h : AnalyticAt ℝ (fun u => G.proj (fun y => m.W y u) x) 0 := by
      simp only [Grid.proj, div_eq_mul_inv]
      exact (Finset.analyticAt_fun_sum _ (fun j _ => hw _)).mul analyticAt_const
    have he : (m.averaged G).K x = fun u => (G.proj (fun y => m.W y u) x)⁻¹ := by
      funext u
      simp only [K, averaged, W, Grid.proj, add_right_comm x u]
    rw [he]
    exact h.inv hp.ne'
  · intro x
    rw [hb]
    exact Taylor.smooth_proj hm.drift x
  · intro x
    rw [hr]
    exact Taylor.smooth_proj hm.potential x
  · intro x
    rw [hb]
    have h : ∀ᶠ u in 𝓝 0, ∀ j ∈ range G.q₀, m.B (x + j * G.T) u 0 = 0 :=
      (eventually_all_finset _).mpr fun j _ => hm.drift_zero _
    filter_upwards [h] with u hu
    rw [Grid.proj, sum_eq_zero hu, zero_div]
  · intro x
    rw [hr]
    have h : ∀ᶠ u in 𝓝 0, ∀ j ∈ range G.q₀, m.R (x + j * G.T) u 0 = 0 :=
      (eventually_all_finset _).mpr fun j _ => hm.potential_zero _
    filter_upwards [h] with u hu
    rw [Grid.proj, sum_eq_zero hu, zero_div]


/-- For differentiable coefficient functions, the phase derivative
at each positive degree. -/
def velocity (U : ℝ → Motion) (x : ℝ) : Motion := fun h => deriv (fun y => U y h) x

abbrev Integrand := ℝ → ℝ → ℝ → ℝ → ℝ

/-- The formal equations and zero action use the coefficients of edgeJet.
The model hypotheses justify the derivatives for the effective integrand
in Lemma 4.2. Each action density coefficient is required to be regular. -/
structure FormalStationary (T y : ℝ) (F : Integrand) (U P : ℝ → Motion) : Prop where
  analytic : ∀ h, Regular T (fun x => U x h)
  anchored : ∀ h, U y h = 0
  mom_regular : ∀ h, Regular T (fun x => P x h)
  momentum : ∀ x, series (P x) = raw (Edge.mom (edgeJet (F x))) (U x) (velocity U x)
  euler : ∀ x, tangent P x = raw (Edge.force (edgeJet (F x))) (U x) (velocity U x)
  zero_action : ∀ n,
    Regular T (fun x => cf n (raw (edgeJet (F x)) (U x) (velocity U x))) ∧
    (∫ x in 0..T, cf n (raw (edgeJet (F x)) (U x) (velocity U x))) = 0

/-- In particular the coefficientwise Euler equation holds with genuine
derivatives, even at the specified anchor. -/
theorem FormalStationary.hasDerivAt {T y : ℝ} {F : Integrand} {U P : ℝ → Motion}
    (hs : FormalStationary T y F U P) (x : ℝ) (h : ℕ) :
    HasDerivAt (fun z => P z h)
      (cf (h+1) (raw (Edge.force (edgeJet (F x))) (U x) (velocity U x))) x := by
  rw [← hs.euler x, tangent, cf_series]
  exact ((hs.mom_regular h).an x).differentiableAt.hasDerivAt

theorem Solution.toFormal {m : Model} {U P : ℝ → Motion} (hm : m.Hypotheses)
    (sol : Solution G (fun x => (m.square x).evaluate) U P) :
    FormalStationary G.T G.y (effectiveIntegrand G m) U P := by
  have he (x : ℝ) : edgeJet (effectiveIntegrand G m x) = ((m.averaged G).square x).edge :=
    (m.averaged G).integrand_jet (m.averaged_hypotheses G hm) x
  refine ⟨sol.regU, sol.anchor, sol.regP, ?_, ?_, ?_⟩
  · intro x
    rw [he, Square.momentum, m.sq_effective G hm]
    exact sol.momentum x
  · intro x
    rw [he, Square.force, m.sq_effective G hm]
    exact sol.balance x
  · intro n
    simp_rw [he, Square.value, m.sq_effective G hm]
    exact sol.action n

/-- **Lemma 4.2**, at an arbitrary anchor G.y. The finite data need
only pass the tests through J.N n. The limiting Taylor coefficients are
those of the unaveraged real square, and the conclusion uses the Taylor
coefficients of the actual harmonic-mean integrand. The grid hypotheses
are exactly the supplied sampling and primitive statements. -/
theorem lemma42 {J : Finite G} {m : Model} (hs : Sampling G) (hl : Primitive G)
    (hj : ScaledStationary J) (hm : m.Hypotheses)
    (hc : TaylorLimit G J.L (fun x => edgeJet (m.integrand x))) :
    ∃ U P V, Limits J U P V ∧ FormalStationary G.T G.y (effectiveIntegrand G m) U P := by
  simp_rw [m.integrand_jet hm] at hc
  obtain ⟨U,P,V,hv,hsol⟩ := scaled_passage hs hl hj hc (m.base hm)
  exact ⟨U,P,V,hv,hsol.toFormal hm⟩

/-- The equations use Taylor coefficients of the divided edge with s=ν^β r.
Each fixed displacement coefficient at the anchor must tend to zero. -/
def Tested (G : Grid) (L : Lagrangian) (β lam : ℝ) (u p : Family G Motion)
    (N : ℕ → ℕ) : Prop :=
  ScaledStationary (G := G) ⟨scaledJets G L β lam, u, p, N⟩

/-- Uniform convergence in the phase (before restriction to the grid). -/
def UniformTaylorLimit (G : Grid) (L : Lagrangian) (β lam : ℝ) (m : Model) : Prop :=
  ∀ a b c, Regular (((2 : ℕ) : ℝ) * Real.pi) (fun x => edgeJet (m.integrand x) a b c) ∧
    ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, ∀ x,
      |edgeJet (divided G L β lam n x) a b c - edgeJet (m.integrand x) a b c| < ε

theorem divided_passage {L : Lagrangian} {β lam : ℝ} {m : Model}
    {u p : Family G Motion} {N : ℕ → ℕ} (hs : Sampling G) (hl : Primitive G)
    (hj : Tested G L β lam u p N) (hm : m.Hypotheses)
    (hc : UniformTaylorLimit G L β lam m) :
    ∃ U P V, Limits (G := G) ⟨scaledJets G L β lam, u, p, N⟩ U P V ∧
      FormalStationary G.T G.y (effectiveIntegrand G m) U P := by
  refine lemma42 (J := ⟨scaledJets G L β lam, u, p, N⟩) hs hl hj hm ?_
  intro a b c
  refine ⟨(hc a b c).1, fun ε hε => ?_⟩
  filter_upwards [(hc a b c).2 ε hε] with n hn i
  exact hn (G.phase n i)


/-! ## From joint analyticity to the coefficient hypotheses -/
namespace Taylor

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem analytic_last {F : E × ℝ → ℝ} {p : E × ℝ} (hf : AnalyticAt ℝ F p) :
    AnalyticAt ℝ (fun z : E × ℝ => deriv (fun t => F (z.1,t)) z.2) p := by
  have ha := ((ContinuousLinearMap.apply ℝ ℝ ((0 : E), (1 : ℝ))).analyticAt _).comp hf.fderiv
  apply ha.congr
  filter_upwards [hf.eventually_analyticAt] with z hz
  have hh : HasDerivAt (fun t : ℝ => (z.1,t)) (0,1) z.2 :=
    (hasDerivAt_const _ _).prodMk (hasDerivAt_id _)
  exact (hz.differentiableAt.hasFDerivAt.comp_hasDerivAt z.2 hh).deriv.symm

theorem analytic_iter {F : E × ℝ → ℝ} {p : E × ℝ} (hf : AnalyticAt ℝ F p) (n : ℕ) :
    AnalyticAt ℝ (fun z : E × ℝ => iteratedDeriv n (fun t => F (z.1,t)) z.2) p := by
  induction n with
  | zero => simpa only [iteratedDeriv_zero, Prod.mk.eta] using hf
  | succ n ih =>
    simp only [iteratedDeriv_succ]
    exact analytic_last ih

theorem analytic_coef {F : E × ℝ → ℝ} {x : E} (hf : AnalyticAt ℝ F (x,0)) (n : ℕ) :
    AnalyticAt ℝ (fun y => tcoef (fun t => F (y,t)) n) x := by
  unfold tcoef
  simp only [div_eq_mul_inv]
  exact (analytic_iter hf n).curry_left.mul analyticAt_const

theorem smooth_of_joint {f : ℝ → ℝ → ℝ}
    (hf : AnalyticAt ℝ (fun p : ℝ × ℝ => f p.1 p.2) (0,0)) : Smooth f := by
  refine ⟨?_, fun c => analytic_coef hf c⟩
  have hc : ContinuousAt (fun x : ℝ => (x, (0 : ℝ))) 0 := by fun_prop
  exact (hc.tendsto.eventually hf.eventually_analyticAt).mono fun x hx => hx.curry_right

end Taylor

namespace Model

/-- Joint analyticity and periodicity at the reference circle. The conditions
on b and P only concern germs about (u,r)=(0,0). -/
structure PhaseData (f : ℝ → ℝ → ℝ → ℝ) : Prop where
  analytic : ∀ x, AnalyticAt ℝ (fun p : (ℝ × ℝ) × ℝ => f p.1.1 p.1.2 p.2) ((x,0),0)
  periodic : ∀ x, ∀ᶠ u in 𝓝 0, ∀ᶠ r in 𝓝 0,
    f (x + 2*Real.pi + u) u r = f (x+u) u r
  zero : ∀ x, ∀ᶠ u in 𝓝 0, f (x+u) u 0 = 0

structure Analytic (m : Model) : Prop where
  positive : ∀ x, 0 < m.k x
  stiffness : Regular (2*Real.pi) m.k
  drift : PhaseData m.b
  potential : PhaseData m.pot

attribute [local fun_prop] analyticAt_fst analyticAt_snd

theorem PhaseData.smooth {f : ℝ → ℝ → ℝ → ℝ} (hf : PhaseData f) (x : ℝ) :
    Taylor.Smooth (fun u r => f (x+u) u r) := by
  apply Taylor.smooth_of_joint
  have h : AnalyticAt ℝ (fun z : ℝ × ℝ => ((x+z.1,z.1),z.2)) (0,0) := by fun_prop
  have a := hf.analytic (x+0)
  exact a.comp (f := fun z : ℝ × ℝ => ((x+z.1,z.1),z.2)) h

theorem Analytic.hyp {m : Model} (hm : Analytic m) : m.Hypotheses :=
  ⟨hm.positive, fun x => (hm.stiffness.an (x+0)).comp (analyticAt_const.add analyticAt_id),
    hm.drift.smooth, hm.potential.smooth, hm.drift.zero, hm.potential.zero⟩

theorem Analytic.regular {m : Model} (hm : Analytic m) (a b c : ℕ) :
    Regular (2*Real.pi) (fun x => edgeJet (m.integrand x) a b c) := by
  constructor
  · intro x
    let F := fun z : ((ℝ × ℝ) × ℝ) × ℝ => m.integrand z.1.1.1 z.1.1.2 z.2 z.1.2
    let p : ((ℝ × ℝ) × ℝ) × ℝ := (((x,0),0),0)
    let ξ := fun z : ((ℝ × ℝ) × ℝ) × ℝ => z.1.1.1 + z.1.1.2
    have hx : AnalyticAt ℝ ξ p := by unfold ξ; fun_prop
    have hy : AnalyticAt ℝ (fun z : ((ℝ × ℝ) × ℝ) × ℝ =>
        ((ξ z, z.1.1.2),z.1.2)) p := by unfold ξ; fun_prop
    have hv : AnalyticAt ℝ (fun z : ((ℝ × ℝ) × ℝ) × ℝ => z.2) p := by fun_prop
    have hF : AnalyticAt ℝ F p := by
      let Y := fun z : ((ℝ × ℝ) × ℝ) × ℝ => ((ξ z,z.1.1.2),z.1.2)
      have hd := hv.sub ((hm.drift.analytic (ξ p)).comp (f := Y) hy)
      exact ((analyticAt_const.mul ((hm.stiffness.an (ξ p)).comp hx)).mul (hd.pow 2)).add
        ((hm.potential.analytic (ξ p)).comp (f := Y) hy)
    exact Taylor.analytic_coef (Taylor.analytic_coef (Taylor.analytic_coef hF b) c) a
  · intro x
    apply Taylor.tcoef_congr
    filter_upwards [hm.drift.periodic x, hm.potential.periodic x] with u hu hv
    apply Taylor.tcoef_congr
    filter_upwards [hu,hv] with r hr hs
    apply Taylor.tcoef_congr
    exact Eventually.of_forall fun v => by
      simp only [integrand, hr, hs]
      rw [add_right_comm x (2*Real.pi) u, hm.stiffness.per (x+u)]

end Model

end PrimePeriod.Passage
