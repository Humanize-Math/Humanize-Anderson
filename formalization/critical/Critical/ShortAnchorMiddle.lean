import Critical.ShortAnchorEdge

/-! The time integral for the middle multiplier remains bounded by
its interval length after removing two quarter-time heat kernels. -/
noncomputable section
namespace Critical.ShortTest.ShortAt
open PAM4D FixedMass MeasureTheory Modes Readout Shield Shield.Alarm Filter HeatVectors
open scoped FixedMass InnerProductSpace ComplexConjugate Topology
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
local instance : IsProbabilityMeasure (volume : Measure UnitTorus) :=
  ⟨by rw [torusVolume4]; norm_num⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 240000

variable {Ω : Type*} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {φ : UnitTorusMollifier}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {N D ξ a w : ℝ} {b : Record.Band φ W N D ξ a}
  (y : ShortAt b w) (hw : 0 < w) (h₁ : w ≤ 1) (z : Record.Box)

local notation "d₀" => y.random hw h₁ z
local notation "e₀" => y.heated hw h₁ z
local notation "μ₀" => (normalProduct P : Measure (Ω × ℝ))
local notation "ν₀" => (volume : Measure UnitTorus)
local notation "r₀" => y.rawDensity hw h₁ z (μ₀)
local notation "f₀" => preProfile hw h₁ z


private theorem stripped_le (w M : ℝ) (z : Record.Box) (k : Grid 4) :
    strippedSymbol w M z k ≤ 1 + M^2 := by
  have he : 1 ≤ 2 + M^2 := by linarith only [sq_nonneg M]
  have hc : Continuous (fun t : ℝ =>
      HeatVectors.price w z k ^ 2 * Real.exp (-(t*(w^2*(HeatVectors.a z).ω k)))) := by fun_prop
  rw [strippedSymbol,HeatVectors.kernel,← intervalIntegral.integral_const_mul]
  calc
    _ ≤ ∫ _ in (1:ℝ)..(2+M^2), (1:ℝ) := by
      apply intervalIntegral.integral_mono_on he (hc.intervalIntegrable _ _) intervalIntegrable_const
      intro t ht
      rw [HeatVectors.price,← Real.exp_nat_mul,← Real.exp_add,Real.exp_le_one_iff]
      push_cast
      have hp := mul_nonneg (sq_nonneg w) ((HeatVectors.a z).pos k).le
      linarith only [hp,mul_le_mul_of_nonneg_right ht.1 hp]
    _ = _ := by rw [intervalIntegral.integral_const,smul_eq_mul]; ring

theorem stripped_norm {M : ℝ} (hM : 0 < M) : ‖stripped hw hM z‖ ≤ 1 + M^2 := by
  let c (k : Grid 4) := (strippedSymbol w M z k : ℂ)
  have hc (k) : ‖c k‖ ≤ 1 + M^2 := by
    unfold c
    rw [Complex.norm_real,Real.norm_of_nonneg (stripped_coeff_pos hw hM z k).le]
    exact stripped_le w M z k
  have hp : 0 ≤ 1 + M^2 := by positivity
  have he : stripped hw hM z = torusFourierMultiplier c hp hc := by
    apply ContinuousLinearMap.ext
    intro u
    apply (torusOperatorFourierBasis 1).repr.injective
    ext k
    rw [stripped_repr hw hM,torusFourierMultiplier_repr]
  rw [he]
  exact torusFourierMultiplier_norm_le _ _ _

theorem heated_norm : ‖(e₀).J‖ ≤ 2*N^(1/25:ℝ) := by
  have hn := b.param.hn
  have hp := zero_lt_one.trans_le hn
  rw [heated,Random.smoothed_J]
  refine (stripped_norm hw z _).trans ?_
  rw [← Real.rpow_mul_natCast hp.le,show (1/50:ℝ)*(↑(2:ℕ)) = 1/25 by norm_num]
  linarith [Real.one_le_rpow hn (by norm_num : (0:ℝ) ≤ 1/25)]

private theorem form_estimate (v u : UnitTorusL2) :
    |(e₀).form v u| ≤ ‖v‖ * (2*N^(1/25:ℝ) * ‖u‖) :=
  (Complex.abs_re_le_norm _).trans ((norm_inner_le_norm _ _).trans
    (mul_le_mul_of_nonneg_left (((e₀).J.le_opNorm _).trans
      (mul_le_mul_of_nonneg_right (y.heated_norm hw h₁ z) (norm_nonneg _))) (norm_nonneg _)))

namespace EdgeEnvelope
variable {B : ℝ} (hb : 0 ≤ B) (h : EdgeEnvelope B)

include hb h in
theorem right (p : Ends × Ends) :
    |y.edgeR hw h₁ z p| ≤ 2*N^(1/25:ℝ)*B^6 / w^8 := by
  have hn := zero_lt_one.trans_le b.param.hn
  refine (y.form_estimate hw h₁ z _ _).trans ?_
  refine (mul_le_mul (test hw h₁ z hb h p.1)
    (mul_le_mul_of_nonneg_left (test hw h₁ z hb h p.2) (by positivity)) (by positivity)
    (by positivity)).trans_eq ?_
  ring

include hb h in
theorem left {U : ℝ} (hu : 0 ≤ U) (hu' : ‖(e₀).mean (μ₀)‖ ≤ U) (p : Ends) :
    |y.edgeL hw h₁ z (μ₀) p| ≤ 4*N^(1/25:ℝ)*U*B^3 / w^4 := by
  have hn := zero_lt_one.trans_le b.param.hn
  refine (abs_add_le _ _).trans ((add_le_add (y.form_estimate hw h₁ z _ _)
    (y.form_estimate hw h₁ z _ _)).trans ?_)
  have hf := test hw h₁ z hb h p
  refine (add_le_add (mul_le_mul hu' (mul_le_mul_of_nonneg_left hf (by positivity))
      (by positivity) hu) (mul_le_mul hf (mul_le_mul_of_nonneg_left hu' (by positivity))
        (by positivity) (by positivity))).trans_eq ?_
  ring

end EdgeEnvelope
end Critical.ShortTest.ShortAt
