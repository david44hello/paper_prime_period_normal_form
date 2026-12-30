-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Mathlib
public import PrimePeriod.CrossingComparison
public import PrimePeriod.CrossingEnergy

@[expose] public section

noncomputable section
open Filter Set MeasureTheory
open scoped Topology NNReal
namespace PrimePeriod.Crossing

/-- Exponent of the logarithmically enlarged remainder in (pastsum). -/
def loss (n : ℕ) := beta n - 1 / (2*(n:ℝ))

def Ordered (H D : ℝ → ℝ) (n : ℕ) :=
  ∀ a d j A c, Side H D a d j A c → 2*d*(n+1) ≤ j*(3*n+1)

/-- The positive root coefficient in the two-sided local expansion of sqrt H. -/
def rootCoeff (H : ℝ → ℝ) (a : ℝ) (d : ℕ) : ℝ :=
  limUnder (𝓝[≠] a) (fun x => Real.sqrt (H x) / |x-a|^d)

theorem rootCoeff_eq {H : ℝ → ℝ} {a A : ℝ} {d : ℕ}
    (hl : Tendsto (fun x => Real.sqrt (H x) / |x-a|^d) (𝓝[≠] a) (𝓝 A)) :
    rootCoeff H a d = A := hl.limUnder_eq

/-- The error-free past sum uses one representative per top strict zero. -/
def past (μ T : ℝ) (H D : ℝ → ℝ) (n : ℕ) (y : ℝ) : ℝ := by
  classical
  exact (timeFactor μ T (beta n))⁻¹ * ∑ᶠ a : ℝ,
    if a ∈ Ico 0 T ∧ AtIndex H a n ∧ 0 < D a then
      coeff n (rootCoeff H a n) (D a) *
        Real.exp (-(μ*beta n*(T * Int.fract ((y-a)/T))))
    else 0

/-- Residual local estimate for V. In the exceptional region it retains
    the actual scaled polynomial, without using the comparison bound. -/
def LocalEstimate (H D : ℝ → ℝ) (n : ℕ) (g : ℝ → ℝ → ℝ) (K : ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ m in atTop, ∀ y,
    let v := V m (Real.sqrt (H y)) (D y) (g y m)
    (-ε) * m ^ beta n ≤ v ∨
    ∃ a d j A c t, Match H D n a d j A c ∧ 0 ≤ t ∧
      |y-a| ≤ K * m ^ (-(1/(n:ℝ))) ∧
      -gain d j A c t * m ^ beta n - K*m ^ (beta n-1/(n:ℝ)) ≤ v

/-- Residual estimates for U from the full preceding copies of strict intervals.
    Only the top order and a single lower order are needed at a time. -/
def PastEstimate (H D P : ℝ → ℝ) (n : ℕ) (U : ℝ → ℝ → ℝ) (K : ℝ) : Prop :=
  (∃ c : ℝ, 0 < c ∧ ∀ᶠ m in atTop, ∀ y, c * m ^ beta n ≤ U y m) ∧
  ∀ i, Strict H D i → n < 2*i → i < n →
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ᶠ m in atTop, ∀ y a d j A l,
      Match H D n a d j A l → |y-a| ≤ K * m ^ (-(1/(n:ℝ))) →
      P a * m ^ beta n + c * m ^ beta i -
        C * (m ^ loss n * Real.log m + m ^ (beta n / 2)) ≤ U y m

def LowerEstimates (μ T : ℝ) (H D P : ℝ → ℝ) (n : ℕ) : Prop :=
  Ordered H D n → ∃ g U F K, 0 < K ∧ Transfer μ T g U F ∧
    LocalEstimate H D n g K ∧ PastEstimate H D P n U K

variable {μ T : ℝ} {H D P : ℝ → ℝ} {n N i : ℕ}

theorem past_geometric (hμ : 0 < μ) (hT : 0 < T) {b : ℝ} (hb : 0 < b)
    (c m l : ℝ) :
    HasSum (fun k : ℕ => μ*b*c*m^b * Real.exp (-(μ*b*(l+k*T))))
      ((timeFactor μ T b)⁻¹ * (c * Real.exp (-(μ*b*l))) * m^b) := by
  have he := hasSum_geometric_of_lt_one (Real.exp_pos (-(μ*b*T))).le
    (Real.exp_lt_one_iff.mpr (neg_neg_of_pos (by positivity)))
  convert he.mul_left (μ*b*c*m^b * Real.exp (-(μ*b*l))) using 1
  · funext k
    rw [show -(μ*b*(l+k*T)) = -(μ*b*l) + k*(-(μ*b*T)) by ring, Real.exp_add,
        Real.exp_natCast_mul]
    ring
  · unfold timeFactor
    rw [inv_div]
    ring

theorem strict_exponents (hn : 4 ≤ n) (hi : n < 2*i) :
    0 < beta i ∧ beta n/2 ≤ loss n ∧ beta n-1/(n:ℝ) ≤ loss n ∧ loss n < beta i := by
  have hn' : 4 ≤ (n:ℝ) := by exact_mod_cast hn
  have hi' : (n:ℝ) < 2*i := by exact_mod_cast hi
  have hn0 : 0 < (n:ℝ) := by linarith
  have hi0 : 0 < (i:ℝ) := by linarith
  refine ⟨beta_pos (by omega), ?_, ?_, ?_⟩ <;> unfold loss beta <;> field_simp <;> linarith

theorem log_absorbed {s r c E : ℝ} (hr : 0 < r) (hs : s < r) (hc : 0 < c)
    (hE : 0 < E) (B : ℝ) :
    ∀ᶠ m : ℝ in atTop, B + E * (m^s * Real.log m) ≤ c * m^r := by
  have ht := (tendsto_rpow_atTop hr).const_mul_atTop (show 0 < c/2 by positivity)
  filter_upwards [ht.eventually (eventually_ge_atTop B), eventually_gt_atTop 1,
      (isLittleO_log_rpow_atTop (sub_pos.mpr hs)).def (show 0 < c/2/E by positivity)]
    with m hm hm1 hlog
  have hm0 : 0 < m := by linarith
  rw [Real.norm_of_nonneg (Real.log_pos hm1).le,
      Real.norm_of_nonneg (Real.rpow_pos_of_pos hm0 _).le, Real.rpow_sub hm0] at hlog
  have hp := mul_le_mul_of_nonneg_left hlog (show 0 ≤ E * m^s by positivity)
  have he : E*m^s * (c/2/E*(m^r/m^s)) = c/2*m^r := by field_simp
  rw [he] at hp
  change B ≤ c/2*m^r at hm
  linarith

theorem lower_restrictions (h : Profile μ T H N) (ho : Offset T H D)
    (hn : 3*N+1 ≤ 4*n) (hseq : HighSequence μ T H D)
    (hg : Gains H D P n) (hl : LowerEstimates μ T H D P n) :
    Restrictions H D n := by
  have h4 : 4 ≤ n := by have := h.large; omega
  obtain ⟨g,U,F,K,hK,ht,hv,⟨c,hc,hu⟩,hs⟩ :=
    hl fun a d j A l hx => (hg a d j A l hx).1
  have hH : Continuous H := continuous_iff_continuousAt.mpr fun x => (h.analytic x).continuousAt
  have hnot := fun hbound => no_high_sequence ht h.period_pos hH ho.continuous hbound hseq
  have hx := (tendsto_rpow_atTop (beta_pos (show 1 < n by omega))).const_mul_atTop
    (show 0 < c/2 by positivity)
  constructor
  · by_contra hnone
    apply hnot
    intro B
    filter_upwards [hu, hv (c/2) (by positivity), hx.eventually (eventually_ge_atTop B)]
      with m hm hm' hb
    intro y
    change B ≤ c/2*m^beta n at hb
    rcases hm' y with hreg | ⟨a,d,j,A,l,t,⟨ha,he⟩,_⟩
    · linarith [hm y]
    · exact (hnone ⟨a,d,ha.index,ha.saturated,
        (match_indices hn (h.index_le ha.index) ha.positive he).1⟩).elim
  · intro i hi hni hin
    obtain ⟨c',C,hc',hC,hs'⟩ := hs i hi hni hin
    obtain ⟨hbi,h1,h2,h3⟩ := strict_exponents h4 hni
    apply hnot
    intro B
    filter_upwards [hu, hv (c/2) (by positivity), hx.eventually (eventually_ge_atTop B), hs',
      log_absorbed hbi h3 hc' (show 0 < 2*C+K by positivity) B,
      eventually_ge_atTop 1, Real.tendsto_log_atTop.eventually (eventually_ge_atTop 1)]
      with m hm hm' hb hsm herr hm1 hlog
    intro y
    change B ≤ c/2*m^beta n at hb
    rcases hm' y with hreg | ⟨a,d,j,A,l,t,ha,ht',hnear,hv'⟩
    · linarith [hm y]
    · have hgain := (hg a d j A l ha.1).2 ha.2 t ht'
      have hu' := hsm y a d j A l ha hnear
      have hm0 : 0 < m := by linarith
      have hlogm := le_mul_of_one_le_right (Real.rpow_pos_of_pos hm0 (loss n)).le hlog
      have hsmall := mul_le_mul_of_nonneg_left
        ((Real.rpow_le_rpow_of_exponent_le hm1 h1).trans hlogm) hC.le
      have hsmall' := mul_le_mul_of_nonneg_left
        ((Real.rpow_le_rpow_of_exponent_le hm1 h2).trans hlogm) hK.le
      have hg' := mul_le_mul_of_nonneg_right hgain (Real.rpow_pos_of_pos hm0 (beta n)).le
      linarith

end PrimePeriod.Crossing
end
