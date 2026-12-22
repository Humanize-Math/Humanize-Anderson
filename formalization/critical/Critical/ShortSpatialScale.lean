import Critical.ShortRunLocal
import Critical.ShortSpatialExp

/-! Payment of the two exponential tails by the fourth power of the
ratio of radii. All thresholds are independent of the experiment. -/
noncomputable section
namespace Critical.ShortTest.ShortAt
open PAM4D FixedMass MeasureTheory Modes Readout Shield.Alarm Filter HeatVectors
open scoped FixedMass InnerProductSpace ComplexConjugate
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
local instance : IsProbabilityMeasure (volume : Measure UnitTorus) :=
  ⟨by rw [torusVolume4]; norm_num⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 410000

variable {Ω : Type*} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {φ : UnitTorusMollifier}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {N D ξ a w : ℝ} {b : Record.Band φ W N D ξ a}
  (y : ShortAt b w) (y' : ShortAt b (N^(1/50:ℝ)*w))

variable (hw : 0 < w) (h₁ : w ≤ 1) (z : Record.Box)

local notation "d₀" => y.random hw h₁ z
local notation "τ" => (volume : Measure UnitTorus)
local notation "μ₀" => (normalProduct P : Measure (Ω × ℝ))
local notation "ν₀" => (spatialLaw hw : Measure UnitTorus)

structure Payment (k B δ K c N : ℝ) : Prop where
  changes : k+4*B+(10*δ)⁻¹ + N ≤ c*N^2
  terminal : k+4*B+4*N ≤ c*N^2
  input : 3*K+4*N ≤ c*N^2

theorem eventual_payment (A B δ K : ℝ) {c : ℝ} (hc : 0 < c) :
    ∀ᶠ N in atTop, ∀ k : ℕ, (k:ℝ) ≤ A*N → Payment (k:ℝ) B δ K c N := by
  filter_upwards [eventual_change_price A B δ hc,
    eventual_change_price A (|B|+|K|) 1 (by positivity : 0 < c/4)] with N h₁ h₂ k hk
  have he := h₂ k hk
  have hn : 0 ≤ (k:ℝ) := by positivity
  norm_num at he
  exact ⟨h₁ k hk,by linarith only [he,hn,le_abs_self B,abs_nonneg B,abs_nonneg K],
    by linarith only [he,hn,le_abs_self K,abs_nonneg K,abs_nonneg B]⟩

variable {K c : ℝ}
local notation "δ₀" => Real.exp (-(b.β*N))
local notation "fee₀" => Payment (b.layers.k:ℝ) b.layers.B b.layers.δ K c N

theorem minimum_ratio (hl : Real.exp (-N) ≤ w) :
    Real.exp (-4*N) ≤ (w/δ₀)^4 := by
  have he : δ₀ ≤ 1 := Real.exp_le_one_iff.mpr (neg_nonpos.mpr
    (mul_nonneg b.hβ.le (zero_le_one.trans b.param.hn)))
  rw [show -4*N = (↑(4:ℕ):ℝ)*(-N) by push_cast; ring,Real.exp_nat_mul]
  exact pow_le_pow_left₀ (Real.exp_pos _).le
    (hl.trans (le_div_self (le_trans (Real.exp_pos _).le hl) (Real.exp_pos _) he)) _

theorem Payment.end_cost (h : fee₀) (hl : Real.exp (-N) ≤ w) :
    Real.exp ((b.layers.k:ℝ)+4*b.layers.B-c*N^2) ≤ (w/δ₀)^4 :=
  (Real.exp_le_exp.mpr (show (b.layers.k:ℝ)+4*b.layers.B-c*N^2 ≤ -4*N by linarith only [h.terminal])).trans (minimum_ratio (b := b) hl)

theorem Payment.start_cost (h : fee₀) (hl : Real.exp (-N) ≤ w) (hk : 0 < K) :
    Real.exp (-(c*N^2))*K ≤ (w/δ₀)^4/K^2 := by
  apply (le_div_iff₀ (sq_pos_of_pos hk)).mpr
  rw [mul_assoc,← pow_succ']
  have hh : K ≤ Real.exp K := by linarith only [Real.add_one_le_exp K]
  refine (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hk.le hh _) (Real.exp_pos _).le).trans ?_
  rw [← Real.exp_nat_mul,← Real.exp_add]
  apply le_trans _ (minimum_ratio (b := b) hl)
  rw [Real.exp_le_exp]
  push_cast
  linarith only [h.input]

end Critical.ShortTest.ShortAt
