-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Mathlib
public import PrimePeriod.Passage

@[expose] public section
noncomputable section
namespace PrimePeriod.Passage
namespace ScaledLimits
open Filter Topology

/-! We differentiate first in the velocity and then in r, as in edgeJet.
After those two extractions the entire dependence on ν outside the
coefficient profile is a scalar power. -/

variable {G : Grid} {L : Lagrangian} {t₀ β lam : ℝ} {j : ℕ}

def coef (L : Lagrangian) (b c : ℕ) (x t : ℝ) :=
  tcoef (fun z => tcoef (fun d => L x d z t) b) c

def profile (L : Lagrangian) (lam : ℝ) (a b c : ℕ) (x t : ℝ) :=
  tcoef (fun u => Real.exp (lam * u) ^ c * coef L b c (x + u) t) a

def weight (β : ℝ) (b c : ℕ) := (b : ℝ) + β * c

theorem scale_deriv (f : ℝ → ℝ) (s : ℝ) (n : ℕ) (x : ℝ) :
    iteratedDeriv n (fun y => f (s * y)) x = s^n * iteratedDeriv n f (s*x) := by
  induction n generalizing x with
  | zero => simp
  | succ n ih =>
    rw [iteratedDeriv_succ, show iteratedDeriv n (fun y => f (s*y)) =
      (fun y => s^n * iteratedDeriv n f (s*y)) from funext ih, deriv_const_mul_field,
      deriv_comp_mul_left, smul_eq_mul, iteratedDeriv_succ, pow_succ, mul_assoc]

theorem scale_coef (s : ℝ) (f : ℝ → ℝ) (n : ℕ) :
    tcoef (fun y => f (s*y)) n = s^n * tcoef f n := by
  rw [tcoef, scale_deriv, mul_zero, tcoef, mul_div_assoc]

theorem const_coef (s : ℝ) (f : ℝ → ℝ) (n : ℕ) :
    tcoef (fun y => s * f y) n = s * tcoef f n := by
  rw [tcoef, iteratedDeriv_const_mul_field, tcoef, mul_div_assoc]

theorem scaled_v (G : Grid) (L : Lagrangian) (β lam : ℝ) (n : ℕ) (x u r : ℝ) (b : ℕ) :
    tcoef (fun v => divided G L β lam n x u v r) b =
    (G.ν n ^ b / G.ν n ^ 2) *
      tcoef (fun d => L (x+u) d ((G.ν n ^ β * Real.exp (lam*u))*r) (G.t n)) b := by
  unfold divided
  rw [mul_right_comm (G.ν n ^ β) r]
  let f := fun d => L (x+u) d (G.ν n ^ β * Real.exp (lam*u) * r) (G.t n)
  change tcoef (fun v => f (G.ν n*v) / G.ν n^2) b = _ * tcoef f b
  rw [tcoef, iteratedDeriv_div_const, scale_deriv, mul_zero, tcoef]
  ring

theorem scaled_vr (G : Grid) (L : Lagrangian) (β lam : ℝ) (n : ℕ) (x u : ℝ) (b c : ℕ) :
    tcoef (fun r => tcoef (fun v => divided G L β lam n x u v r) b) c =
    (G.ν n ^ b * (G.ν n ^ β)^c / G.ν n ^ 2) *
      (Real.exp (lam*u)^c * coef L b c (x+u) (G.t n)) := by
  simp_rw [scaled_v]
  rw [const_coef, scale_coef (G.ν n ^ β * Real.exp (lam*u))
    (fun z => tcoef (fun d => L (x+u) d z (G.t n)) b), mul_pow]
  unfold coef
  ring

theorem exact_scale (G : Grid) (L : Lagrangian) (β lam : ℝ) (n : ℕ) (hn : 0 < G.ν n)
    (x : ℝ) (a b c : ℕ) :
    edgeJet (divided G L β lam n x) a b c =
      G.ν n ^ (weight β b c - 2) * profile L lam a b c x (G.t n) := by
  unfold edgeJet profile weight
  simp_rw [scaled_vr]
  rw [const_coef, Real.rpow_sub hn, Real.rpow_add hn, Real.rpow_natCast,
    Real.rpow_mul_natCast hn.le, Real.rpow_two]

theorem exact_scaledJets (G : Grid) (L : Lagrangian) (β lam : ℝ) (n : ℕ)
    (hn : 0 < G.ν n) (i : G.Site n) (a b c : ℕ) :
    scaledJets G L β lam n i a b c =
      G.ν n ^ (weight β b c - 2) * profile L lam a b c (G.phase n i) (G.t n) :=
  exact_scale G L β lam n hn _ a b c

/-- The hypotheses only concern germs at (x,0,0,t₀). Periodicity is
required for steps near t₀, with no uniform radius in the order of the jet. -/
structure EdgeData (L : Lagrangian) (t₀ : ℝ) : Prop where
  analytic : ∀ x, AnalyticAt ℝ
    (fun z : ((ℝ × ℝ) × ℝ) × ℝ => L z.1.1.1 z.2 z.1.2 z.1.1.2) (((x,t₀),0),0)
  periodic : ∀ᶠ t in 𝓝 t₀, ∀ x, ∀ᶠ z in 𝓝 0, ∀ᶠ d in 𝓝 0,
    L (x+2*Real.pi) d z t = L x d z t

structure Approach (G : Grid) : Prop where
  step : Tendsto G.t atTop (𝓝 G.t₀)
  right : ∀ᶠ n in atTop, 0 < G.ν n

attribute [local fun_prop] analyticAt_fst analyticAt_snd

namespace EdgeData

theorem analytic_coef (hl : EdgeData L t₀) (b c : ℕ) (x : ℝ) :
    AnalyticAt ℝ (fun z : ℝ × ℝ => coef L b c z.1 z.2) (x,t₀) :=
  Taylor.analytic_coef (Taylor.analytic_coef (hl.analytic x) b) c

theorem periodic_coef (hl : EdgeData L t₀) (b c : ℕ) :
    ∀ᶠ t in 𝓝 t₀, Function.Periodic (fun x => coef L b c x t) (2*Real.pi) := by
  filter_upwards [hl.periodic] with t ht x
  exact Taylor.tcoef_congr ((ht x).mono fun z hz => Taylor.tcoef_congr hz b) c

theorem regular_coef (hl : EdgeData L t₀) (b c : ℕ) :
    Regular (2*Real.pi) (fun x => coef L b c x t₀) :=
  ⟨fun x => (hl.analytic_coef b c x).curry_left, (hl.periodic_coef b c).self_of_nhds⟩

theorem analytic_profile (hl : EdgeData L t₀) (lam : ℝ) (a b c : ℕ) (x : ℝ) :
    AnalyticAt ℝ (fun z : ℝ × ℝ => profile L lam a b c z.1 z.2) (x,t₀) := by
  let H := fun z : (ℝ × ℝ) × ℝ => (z.1.1 + z.2, z.1.2)
  have hh : AnalyticAt ℝ H ((x,t₀),0) := by unfold H; fun_prop
  have he : AnalyticAt ℝ (fun z : (ℝ × ℝ) × ℝ => Real.exp (lam * z.2)^c) ((x,t₀),0) := by
    fun_prop
  exact Taylor.analytic_coef
    (he.mul ((hl.analytic_coef b c (x+0)).comp (f := H) hh)) a

theorem periodic_profile (hl : EdgeData L t₀) (lam : ℝ) (a b c : ℕ) :
    ∀ᶠ t in 𝓝 t₀, Function.Periodic (fun x => profile L lam a b c x t) (2*Real.pi) := by
  filter_upwards [hl.periodic_coef b c] with t ht x
  apply Taylor.tcoef_congr
  filter_upwards with u
  rw [add_right_comm x (2 * Real.pi)]
  exact congrArg (_ * ·) (ht (x+u))

end EdgeData

/-- Compactness in phase gives one step neighborhood for the whole real line.
No control of higher derivatives on a fixed complex strip is involved. -/
theorem uniform_phase {F : ℝ → ℝ → ℝ}
    (h : ∀ x, ContinuousAt (fun z : ℝ × ℝ => F z.1 z.2) (t₀,x))
    (hp : ∀ᶠ t in 𝓝 t₀, Function.Periodic (F t) (2*Real.pi))
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ t in 𝓝 t₀, ∀ x, |F t x - F t₀ x| < ε := by
  have hu : ∀ᶠ t in 𝓝 t₀, ∀ x ∈ Set.Icc 0 (2*Real.pi), |F t x - F t₀ x| < ε := by
    apply isCompact_Icc.eventually_forall_of_forall_eventually
    intro x _
    have h0 : ContinuousAt (fun z : ℝ × ℝ => F t₀ z.2) (t₀,x) :=
      (h x).comp (f := fun z : ℝ × ℝ => (t₀,z.2)) (x := (t₀,x)) (by fun_prop)
    have hd := (h x).sub h0
    simpa only [Real.dist_eq, Pi.sub_apply, sub_self, sub_zero] using
      Metric.tendsto_nhds.mp hd.tendsto ε hε
  filter_upwards [hu, hp] with t ht hpt x
  have hd : Function.Periodic (fun y => F t y - F t₀ y) (2*Real.pi) :=
    fun y => by simp only [hpt y, hp.self_of_nhds y]
  obtain ⟨y,hy,he⟩ := hd.exists_mem_Ico₀ (by positivity) x
  exact lt_of_eq_of_lt (congrArg abs he) (ht y ⟨hy.1,hy.2.le⟩)

/-- All discarded lower weights vanish as functions of phase and of the
nearby step. Vanishing only at the limiting step would not suffice. -/
def Below (L : Lagrangian) (t₀ β : ℝ) : Prop :=
  ∀ b c, weight β b c < 2 → ∀ᶠ t in 𝓝 t₀, ∀ x, coef L b c x t = 0

/-- Coefficients of the terms exactly on the line b + βc = 2. The shift
and exponential are kept before taking the remaining displacement jet. -/
def Principal (L : Lagrangian) (t₀ β lam : ℝ) (m : Model) : Prop :=
  ∀ b c x u,
    tcoef (fun r => tcoef (fun v => m.integrand x u v r) b) c =
      if weight β b c = 2 then Real.exp (lam*u)^c * coef L b c (x+u) t₀ else 0

theorem Principal.jet {m : Model} (hm : Principal L t₀ β lam m) (a b c : ℕ) (x : ℝ) :
    edgeJet (m.integrand x) a b c =
      if weight β b c = 2 then profile L lam a b c x t₀ else 0 := by
  unfold edgeJet
  simp_rw [hm b c]
  split
  next => rfl
  next => simp [tcoef]

theorem uniform_limit {m : Model} (hl : EdgeData L G.t₀) (hg : Approach G)
    (hz : Below L G.t₀ β) (hm : Principal L G.t₀ β lam m) :
    UniformTaylorLimit G L β lam m := by
  intro a b c
  have hr : Regular (2*Real.pi) (fun x => profile L lam a b c x G.t₀) :=
    ⟨fun x => (hl.analytic_profile lam a b c x).curry_left,
      (hl.periodic_profile lam a b c).self_of_nhds⟩
  constructor
  · simp_rw [hm.jet]
    by_cases hw : weight β b c = 2
    · simpa only [ite_eq_left hw, Nat.cast_ofNat] using hr
    · simp only [ite_eq_right hw]
      exact ⟨fun _ => analyticAt_const, fun _ => rfl⟩
  intro ε hε
  rcases lt_or_ge (weight β b c) 2 with hw | hw
  · filter_upwards [hg.right, hg.step.eventually (hz b c hw)] with n hn he x
    rw [exact_scale _ _ _ _ _ hn, hm.jet, ite_eq_right hw.ne]
    simp [profile, he, tcoef, hε]
  let δ := weight β b c - 2
  have hδ : 0 ≤ δ := sub_nonneg.mpr hw
  let F := fun t x => (t - G.t₀) ^ δ * profile L lam a b c x t
  have hf (x) : ContinuousAt (fun z : ℝ × ℝ => F z.1 z.2) (G.t₀,x) := by
    have h1 := (hl.analytic_profile lam a b c x).continuousAt
    have h2 : ContinuousAt (fun z : ℝ × ℝ => profile L lam a b c z.2 z.1) (G.t₀,x) :=
      h1.comp (f := fun z : ℝ × ℝ => (z.2,z.1)) (x := (G.t₀,x)) (by fun_prop)
    exact (((continuous_fst.sub (continuous_const (y := G.t₀))).continuousAt).rpow_const
      (Or.inr hδ)).mul h2
  have hp : ∀ᶠ t in 𝓝 G.t₀, Function.Periodic (F t) (2*Real.pi) := by
    filter_upwards [hl.periodic_profile lam a b c] with t ht x
    exact congrArg (_ * ·) (ht x)
  have he (x) : edgeJet (m.integrand x) a b c = F G.t₀ x := by
    rw [hm.jet]
    by_cases e : weight β b c = 2
    · simp [F, δ, e]
    · simp [F, e, Real.zero_rpow (show δ ≠ 0 from sub_ne_zero.mpr e)]
  filter_upwards [hg.right, hg.step.eventually (uniform_phase hf hp hε)] with n hn hu x
  rw [exact_scale _ _ _ _ _ hn, he]
  exact hu x


def oddOrder (j : ℕ) := 2*j - 1
def oddScale (j : ℕ) : ℝ := 2 / (oddOrder j : ℝ)
def evenScale (j : ℕ) : ℝ := 1 / (j : ℝ)

theorem odd_pos (hj : 0 < j) : 0 < oddOrder j := by unfold oddOrder; omega

theorem weight_lt {q r : ℕ} (hq : 0 < q) (b c : ℕ) :
    weight (r / (q : ℝ)) b c < 2 ↔ b*q + r*c < 2*q := by
  have h : (0 : ℝ) < q := by exact_mod_cast hq
  rw [weight, div_mul_eq_mul_div, add_div_eq_mul_add_div _ _ h.ne', div_lt_iff₀ h]
  norm_cast

theorem weight_eq {q r : ℕ} (hq : 0 < q) (b c : ℕ) :
    weight (r / (q : ℝ)) b c = 2 ↔ b*q + r*c = 2*q := by
  have h : (0 : ℝ) < q := by exact_mod_cast hq
  rw [weight, div_mul_eq_mul_div, add_div_eq_mul_add_div _ _ h.ne', div_eq_iff h.ne']
  norm_cast

theorem odd_line (hj : 0 < j) (b c : ℕ) :
    weight (oddScale j) b c = 2 ↔ (b = 0 ∧ c = oddOrder j) ∨ (b = 2 ∧ c = 0) := by
  have h := weight_eq (r := 2) (odd_pos hj) b c
  norm_num only [Nat.cast_ofNat] at h
  rw [oddScale, h]
  unfold oddOrder
  match b with
  | 0 => rw [zero_mul]; omega
  | 1 => rw [one_mul]; omega
  | 2 => omega
  | b+3 => rw [add_mul]; omega

theorem even_line (hj : 0 < j) (b c : ℕ) :
    weight (evenScale j) b c = 2 ↔
      (b = 0 ∧ c = 2*j) ∨ (b = 1 ∧ c = j) ∨ (b = 2 ∧ c = 0) := by
  have h := weight_eq (r := 1) hj b c
  rw [Nat.cast_one] at h
  rw [evenScale, h]
  match b with
  | 0 => rw [zero_mul]; omega
  | 1 => rw [one_mul]; omega
  | 2 => omega
  | b+3 => rw [add_mul]; omega

/-- The two induction assumptions on L(y,0,z;t) and L_d(y,0,z;t).
The coefficients are taken on the current edge, after all prior changes. -/
structure Orders (L : Lagrangian) (t₀ : ℝ) (l j : ℕ) : Prop where
  diagonal : ∀ c < l, ∀ᶠ t in 𝓝 t₀, ∀ x, coef L 0 c x t = 0
  linear : ∀ c < j, ∀ᶠ t in 𝓝 t₀, ∀ x, coef L 1 c x t = 0

theorem odd_below (hj : 0 < j) (ho : Orders L t₀ (oddOrder j) j) :
    Below L t₀ (oddScale j) := by
  intro b c hb
  have h := weight_lt (r := 2) (odd_pos hj) b c
  norm_num only [Nat.cast_ofNat] at h
  have hh := h.mp hb
  match b with
  | 0 => rw [zero_mul] at hh; exact ho.diagonal c (by omega)
  | 1 => rw [one_mul] at hh; unfold oddOrder at hh; exact ho.linear c (by omega)
  | b+2 => rw [add_mul] at hh; omega

theorem even_below (hj : 0 < j) (ho : Orders L t₀ (2*j) j) :
    Below L t₀ (evenScale j) := by
  intro b c hb
  have h := weight_lt (r := 1) hj b c
  rw [Nat.cast_one] at h
  have hh := h.mp hb
  rw [one_mul] at hh
  match b with
  | 0 => rw [zero_mul] at hh; exact ho.diagonal c (by omega)
  | 1 => rw [one_mul] at hh; exact ho.linear c (by omega)
  | b+2 => rw [add_mul] at hh; omega


/-- Extract k from the quadratic term of the current edge. -/
def k (L : Lagrangian) (t₀ x : ℝ) := -2 * coef L 2 0 x t₀
def V (L : Lagrangian) (t₀ : ℝ) (j : ℕ) (x : ℝ) := coef L 0 (oddOrder j) x t₀
def D (L : Lagrangian) (t₀ : ℝ) (j : ℕ) (x : ℝ) := coef L 1 j x t₀ / k L t₀ x
def U (L : Lagrangian) (t₀ : ℝ) (j : ℕ) (x : ℝ) :=
  k L t₀ x * D L t₀ j x ^ 2 + 2 * coef L 0 (2*j) x t₀

/-- Written as a product of powers, with exp(lam*u)^m = exp(m*lam*u). -/
def mode (lam : ℝ) (m : ℕ) (F : ℝ → ℝ) (x u r : ℝ) :=
  Real.exp (lam*u)^m * F x * r^m

def oddModel (L : Lagrangian) (t₀ lam : ℝ) (j : ℕ) : Model where
  k := k L t₀
  b := fun _ _ _ => 0
  pot := mode lam (oddOrder j) (V L t₀ j)

def evenModel (L : Lagrangian) (t₀ lam : ℝ) (j : ℕ) : Model where
  k := k L t₀
  b := mode lam j (D L t₀ j)
  pot := mode lam (2*j) (fun x => (1/2)*U L t₀ j x)

theorem mode_exp (lam : ℝ) (m : ℕ) (F : ℝ → ℝ) (x u r : ℝ) :
    mode lam m F x u r = r^m * Real.exp (m * lam * u) * F x := by
  rw [mode, mul_assoc (m : ℝ), Real.exp_natCast_mul]
  ring

theorem mono_coef (A : ℝ) (m c : ℕ) :
    tcoef (fun r => A * r^m) c = if c = m then A else 0 := by
  rw [const_coef A (fun r => r^m), tcoef, iteratedDeriv_fun_pow_zero]
  split
  next e =>
    subst c
    have h : (m.factorial : ℝ) ≠ 0 := by positivity
    rw [div_self h, mul_one]
  next => simp

theorem kinetic_coef (L : Lagrangian) (t₀ lam x u : ℝ) (c : ℕ) :
    tcoef (fun _ => -((1/2)*k L t₀ (x+u))) c =
      if c = 0 then Real.exp (lam*u)^c * coef L 2 c (x+u) t₀ else 0 := by
  by_cases hc : c = 0
  · subst c
    simp [tcoef, k]
  · simp [tcoef, iteratedDeriv_const, hc]

theorem odd_principal (L : Lagrangian) (t₀ lam : ℝ) (hj : 0 < j) :
    Principal L t₀ (oddScale j) lam (oddModel L t₀ lam j) := by
  intro b c x u
  simp only [odd_line hj]
  unfold Model.integrand
  simp_rw [Nat.cast_ofNat, Taylor.velocity_poly]
  match b with
  | 0 =>
    by_cases hc : c = oddOrder j <;> simp [oddModel, V, mode, mono_coef, hc]
  | 1 => simp [oddModel, tcoef]
  | 2 => simpa [oddModel] using kinetic_coef L t₀ lam x u c
  | n+3 => simp [tcoef, show n+3 ≠ 1 by omega, show n+3 ≠ 2 by omega]

/-- The two terms in the potential cancel precisely the drift square. -/
theorem complete_square (L : Lagrangian) (t₀ lam : ℝ) (j : ℕ) (x u r : ℝ) :
    (evenModel L t₀ lam j).pot x u r - (1/2)*k L t₀ x *
      ((evenModel L t₀ lam j).b x u r)^2 =
    Real.exp (lam*u)^(2*j) * coef L 0 (2*j) x t₀ * r^(2*j) := by
  simp only [evenModel, mode, U, mul_comm 2 j, pow_mul]
  ring

theorem linear_term (hk : ∀ x, 0 < k L t₀ x) (lam : ℝ) (j : ℕ) (x u r : ℝ) :
    k L t₀ x * (evenModel L t₀ lam j).b x u r =
    Real.exp (lam*u)^j * coef L 1 j x t₀ * r^j := by
  simp only [evenModel, mode, D]
  have hx := (hk x).ne'
  field_simp

theorem even_principal (lam : ℝ) (hj : 0 < j) (hk : ∀ x, 0 < k L t₀ x) :
    Principal L t₀ (evenScale j) lam (evenModel L t₀ lam j) := by
  intro b c x u
  simp only [even_line hj]
  unfold Model.integrand
  simp_rw [Nat.cast_ofNat, Taylor.velocity_poly]
  have hK : (evenModel L t₀ lam j).k = k L t₀ := rfl
  match b with
  | 0 =>
    simp only [hK, ite_true, complete_square, mono_coef]
    by_cases hc : c = 2*j <;> simp [hc]
  | 1 =>
    simp only [hK, one_ne_zero, ite_false, ite_true, linear_term hk, mono_coef]
    by_cases hc : c = j <;> simp [hc]
  | 2 => simpa [evenModel] using kinetic_coef L t₀ lam x u c
  | n+3 => simp [tcoef, show n+3 ≠ 1 by omega, show n+3 ≠ 2 by omega]

theorem odd_limit (hl : EdgeData L G.t₀) (hg : Approach G) (hj : 0 < j)
    (ho : Orders L G.t₀ (oddOrder j) j) (lam : ℝ) :
    UniformTaylorLimit G L (oddScale j) lam (oddModel L G.t₀ lam j) :=
  uniform_limit hl hg (odd_below hj ho) (odd_principal _ _ _ hj)

theorem even_limit (hl : EdgeData L G.t₀) (hg : Approach G) (hj : 0 < j)
    (ho : Orders L G.t₀ (2*j) j) (hk : ∀ x, 0 < k L G.t₀ x) (lam : ℝ) :
    UniformTaylorLimit G L (evenScale j) lam (evenModel L G.t₀ lam j) :=
  uniform_limit hl hg (even_below hj ho) (even_principal _ hj hk)


theorem coef_diagonal (L : Lagrangian) (c : ℕ) (x t : ℝ) :
    coef L 0 c x t = tcoef (fun z => L x 0 z t) c := by
  simp [coef, tcoef]

theorem coef_linear (L : Lagrangian) (c : ℕ) (x t : ℝ) :
    coef L 1 c x t = tcoef (fun z => deriv (fun d => L x d z t) 0) c := by
  simp [coef, tcoef, iteratedDeriv_one]

theorem base_k (L : Lagrangian) (t₀ x : ℝ) :
    k L t₀ x = -iteratedDeriv 2 (fun d => L x d 0 t₀) 0 := by
  simp [k, coef, tcoef, Nat.factorial]
  ring

theorem mode_data {F : ℝ → ℝ} (hF : Regular (2*Real.pi) F) (lam : ℝ)
    {m : ℕ} (hm : m ≠ 0) : Model.PhaseData (mode lam m F) := by
  constructor
  · intro x
    have hf : AnalyticAt ℝ (fun z : (ℝ × ℝ) × ℝ => F z.1.1) ((x,0),0) :=
      (hF.an x).comp (f := fun z : (ℝ × ℝ) × ℝ => z.1.1) (by fun_prop)
    unfold mode
    exact (AnalyticAt.mul (by fun_prop) hf).mul (by fun_prop)
  · intro x
    filter_upwards with u
    filter_upwards with r
    rw [mode, mode, add_right_comm x, hF.per]
  · intro x
    filter_upwards with u
    simp [mode, hm]

theorem regular_k (hl : EdgeData L t₀) : Regular (2*Real.pi) (k L t₀) := by
  have h := hl.regular_coef 2 0
  exact ⟨fun x => analyticAt_const.mul (h.an x), fun x => congrArg ((-2 : ℝ) * ·) (h.per x)⟩

theorem regular_D (hl : EdgeData L t₀) (hk : ∀ x, 0 < k L t₀ x) (j : ℕ) :
    Regular (2*Real.pi) (D L t₀ j) := by
  have h := hl.regular_coef 1 j
  have hs := regular_k hl
  exact ⟨fun x => (h.an x).div (hs.an x) (hk x).ne',
    fun x => congrArg₂ (· / ·) (h.per x) (hs.per x)⟩

theorem regular_U (hl : EdgeData L t₀) (hk : ∀ x, 0 < k L t₀ x) (j : ℕ) :
    Regular (2*Real.pi) (U L t₀ j) := by
  have hd := regular_D hl hk j
  have hs := regular_k hl
  have hp := hl.regular_coef 0 (2*j)
  refine ⟨fun x => ((hs.an x).mul ((hd.an x).pow 2)).add (analyticAt_const.mul (hp.an x)), ?_⟩
  intro x
  unfold U
  have e : coef L 0 (2*j) (x+2*Real.pi) t₀ = coef L 0 (2*j) x t₀ := hp.per x
  rw [hs.per x, hd.per x, e]

theorem odd_analytic (hl : EdgeData L t₀) (hj : 0 < j)
    (hk : ∀ x, 0 < k L t₀ x) (lam : ℝ) :
    (oddModel L t₀ lam j).Analytic :=
  ⟨hk, regular_k hl, ⟨fun _ => analyticAt_const,
    fun _ => Eventually.of_forall fun _ => Eventually.of_forall fun _ => rfl,
    fun _ => Eventually.of_forall fun _ => rfl⟩,
    mode_data (hl.regular_coef 0 (oddOrder j)) lam (odd_pos hj).ne'⟩

theorem even_analytic (hl : EdgeData L t₀) (hj : 0 < j)
    (hk : ∀ x, 0 < k L t₀ x) (lam : ℝ) :
    (evenModel L t₀ lam j).Analytic := by
  have hu := regular_U hl hk j
  have hh : Regular (2*Real.pi) (fun x => (1/2) * U L t₀ j x) :=
    ⟨fun x => analyticAt_const.mul (hu.an x), fun x => congrArg ((1/2 : ℝ) * ·) (hu.per x)⟩
  exact ⟨hk, regular_k hl, mode_data (regular_D hl hk j) lam hj.ne',
    mode_data hh lam (show 2*j ≠ 0 by omega)⟩


/-- The odd-order specialization including the formal effective solution.
Here l=2j-1 and V is the diagonal coefficient of order l. -/
theorem odd_passage (hl : EdgeData L G.t₀) (hg : Approach G) (hj : 0 < j)
    (ho : Orders L G.t₀ (oddOrder j) j) (hk : ∀ x, 0 < k L G.t₀ x)
    (hs : Sampling G) (hp : Primitive G) {u p : Family G Motion} {N : ℕ → ℕ}
    (ht : Tested G L (oddScale j) lam u p N) :
    ∃ X P W, Limits (G := G) ⟨scaledJets G L (oddScale j) lam, u, p, N⟩ X P W ∧
      FormalStationary G.T G.y (effectiveIntegrand G (oddModel L G.t₀ lam j)) X P :=
  divided_passage hs hp ht (odd_analytic hl hj hk lam).hyp (odd_limit hl hg hj ho lam)

/-- The even-order specialization uses D from the *current* edge, including
when j=1. Neither the mean normalization nor rigidity is needed for passage. -/
theorem even_passage (hl : EdgeData L G.t₀) (hg : Approach G) (hj : 0 < j)
    (ho : Orders L G.t₀ (2*j) j) (hk : ∀ x, 0 < k L G.t₀ x)
    (hs : Sampling G) (hp : Primitive G) {u p : Family G Motion} {N : ℕ → ℕ}
    (ht : Tested G L (evenScale j) lam u p N) :
    ∃ X P W, Limits (G := G) ⟨scaledJets G L (evenScale j) lam, u, p, N⟩ X P W ∧
      FormalStationary G.T G.y (effectiveIntegrand G (evenModel L G.t₀ lam j)) X P :=
  divided_passage hs hp ht (even_analytic hl hj hk lam).hyp (even_limit hl hg hj ho hk lam)


/-! Unfolding the projection for use in the two resonance arguments. -/
def A (G : Grid) (L : Lagrangian) (x : ℝ) :=
  (G.proj (fun y => (k L G.t₀ y)⁻¹) x)⁻¹

theorem A_regular (hl : EdgeData L G.t₀) (hk : ∀ x, 0 < k L G.t₀ x) :
    Regular G.T (A G L) ∧ ∀ x, 0 < A G L x := by
  have hs := regular_k hl
  have hi : Regular (2*Real.pi) (fun x => (k L G.t₀ x)⁻¹) :=
    ⟨fun x => (hs.an x).inv (hk x).ne', fun x => congrArg Inv.inv (hs.per x)⟩
  have h := G.reg_proj hi
  have hp (x) : 0 < G.proj (fun y => (k L G.t₀ y)⁻¹) x := by
    have hq := G.hq
    exact div_pos (Finset.sum_pos (fun j _ => inv_pos.mpr (hk _))
      ⟨0,Finset.mem_range.mpr hq⟩) (by positivity)
  exact ⟨⟨fun x => (h.an x).inv (hp x).ne', fun x => congrArg Inv.inv (h.per x)⟩,
    fun x => inv_pos.mpr (hp x)⟩

theorem proj_mode (G : Grid) (lam : ℝ) (m : ℕ) (F : ℝ → ℝ) (x u r : ℝ) :
    G.proj (fun y => mode lam m F y u r) x =
      r^m * Real.exp (m * lam * u) * G.proj F x := by
  simp only [Grid.proj, mode_exp, ← Finset.mul_sum, mul_div_assoc]

theorem odd_effective (G : Grid) (L : Lagrangian) (lam : ℝ) (j : ℕ) (x u v r : ℝ) :
    effectiveIntegrand G (oddModel L G.t₀ lam j) x u v r =
      -(1/2)*A G L (x+u)*v^2 +
      r^(oddOrder j) * Real.exp (oddOrder j * lam * u) *
        G.proj (V L G.t₀ j) (x+u) := by
  simp only [effectiveIntegrand, Model.integrand, Model.averaged, oddModel, proj_mode, A]
  simp [Grid.proj]

theorem even_effective (G : Grid) (L : Lagrangian) (lam : ℝ) (j : ℕ) (x u v r : ℝ) :
    let w := r^j * Real.exp (j * lam * u)
    effectiveIntegrand G (evenModel L G.t₀ lam j) x u v r =
      -(1/2)*A G L (x+u)*(v - w * G.proj (D L G.t₀ j) (x+u))^2 +
      (1/2)*w^2 * G.proj (U L G.t₀ j) (x+u) := by
  have hp : G.proj (fun y => (1/2) * U L G.t₀ j y) (x+u) =
      (1/2) * G.proj (U L G.t₀ j) (x+u) := by
    simp only [Grid.proj, ← Finset.mul_sum, mul_div_assoc]
  simp only [effectiveIntegrand, Model.integrand, Model.averaged, evenModel, proj_mode, A, hp]
  rw [show ((2*j : ℕ) : ℝ) * lam * u = (j * lam * u) + (j * lam * u) by push_cast; ring,
    Real.exp_add, mul_comm 2 j, pow_mul]
  ring

/-- Recover the smallness of the transformed anchor from the pre-scaling
bound at each fixed degree. No uniform bound in h is needed. -/
theorem anchor_limit (hg : Approach G) (hβ : 0 < β) {s : ℕ → ℝ} {h : ℕ} {C : ℝ}
    (hs : ∀ᶠ n in atTop, |s n| ≤ C * (G.ν n ^ β)^(h+1)) :
    Tendsto s atTop (𝓝 0) := by
  have hν : Tendsto G.ν atTop (𝓝 0) := by
    change Tendsto (fun n => G.t n - G.t₀) atTop (𝓝 0)
    simpa only [sub_self] using hg.step.sub_const G.t₀
  have hh : Tendsto (fun n => C * (G.ν n ^ β)^(h+1)) atTop (𝓝 0) := by
    simpa using ((hν.rpow_const_nhds_zero hβ).pow (h+1)).const_mul C
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  filter_upwards [hs, hh.eventually (gt_mem_nhds hε)] with n hn he
  rw [Real.dist_eq, sub_zero]
  exact hn.trans_lt he


theorem oddScale_pos (hj : 0 < j) : 0 < oddScale j :=
  div_pos (by norm_num) (by exact_mod_cast odd_pos hj)

theorem evenScale_pos (hj : 0 < j) : 0 < evenScale j :=
  div_pos one_pos (by exact_mod_cast hj)

/-- Scaling leaves the quadratic stiffness exactly unchanged. -/
theorem divided_stiff (G : Grid) (L : Lagrangian) (β lam : ℝ) (n : ℕ)
    (hn : 0 < G.ν n) (x : ℝ) :
    Edge.stiff (edgeJet (divided G L β lam n x)) = k L (G.t n) x := by
  rw [Edge.stiff, exact_scale _ _ _ _ _ hn]
  simp [weight, profile, tcoef, k]

theorem divided_base (G : Grid) (L : Lagrangian) (β lam : ℝ) (n : ℕ)
    (hn : 0 < G.ν n) (hk : ∀ x, 0 < k L (G.t n) x)
    (hv : ∀ x, L x 0 0 (G.t n) = 0)
    (hd : ∀ x, deriv (fun d => L x d 0 (G.t n)) 0 = 0) (x : ℝ) :
    Edge.Base (edgeJet (divided G L β lam n x)) := by
  refine ⟨by rw [divided_stiff _ _ _ _ _ hn]; exact hk x, fun a b hb => ?_⟩
  rw [exact_scale _ _ _ _ _ hn]
  interval_cases b
  · simp [profile, coef_diagonal, tcoef, hv]
  · simp [profile, coef_linear, tcoef, hd]

end ScaledLimits
end PrimePeriod.Passage
