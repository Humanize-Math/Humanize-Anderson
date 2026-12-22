import Critical.ShortAnchorMiddle
import Critical.ShortSpatialPoint

/-! The mixed contribution has an extra small factor from one
expectation of the heated potential on the test. -/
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


variable {y hw h₁ z} {T : ℝ} (h : y.Tenth hw h₁ z T)
namespace Tenth

private theorem contract
    (u : Ω × ℝ) :
    ‖(e₀).V u (e₀).ψ‖ ≤ ‖y.spatialVector hw h₁ z u‖ := by
  rw [y.heated_V hw h₁ z,ContinuousLinearMap.mul_apply,ContinuousLinearMap.mul_apply]
  have hr : quarter w z (e₀).ψ = (d₀).ψ := restore_profile hw z h₁
  rw [hr]
  apply Lp.norm_le_norm_of_ae_le
  filter_upwards [y.spatial_split hw h₁ z u] with x hx
  rw [hx,norm_mul,Complex.norm_real,Real.norm_of_nonneg (weight_pos hw x).le]
  exact mul_le_of_le_one_left (norm_nonneg _) (weight_small hw x)

theorem sample (u : Ω × ℝ) :
    ‖(e₀).V u (e₀).ψ‖ ≤ b.p.g * h.point.F u ^ 5 := by
  have hp := h.point.one_F u
  have hg := b.p.g_positive
  have hf := zero_lt_one.trans_le hp
  refine (contract (y := y) (hw := hw) (h₁ := h₁) (z := z) u).trans (le_of_sq_le_sq ?_ (by positivity))
  rw [mul_pow,← pow_mul]
  have he : ‖y.spatialVector hw h₁ z u‖^2 ≤ b.p.g^2*h.point.F u :=
    Vector.norm h.point (h.vector u)
  exact he.trans (mul_le_mul_of_nonneg_left (le_self_pow₀ hp (by decide)) (sq_nonneg _))

include h in
theorem mean :
    ‖(e₀).mean (μ₀)‖ ≤ 2*Real.pi*T*N^(-(49/100:ℝ)) := by
  obtain ⟨hi,hb⟩ := h.point.moment_F b.param.hn
  have hn := zero_lt_one.trans_le b.param.hn
  have hg : b.p.g ≤ 2 * Real.pi * N^(-(1/2:ℝ)) := by
    refine le_of_sq_le_sq ((coupling b).trans_eq ?_) (by positivity)
    rw [Real.rpow_neg hn.le,← Real.sqrt_eq_rpow,mul_pow,inv_pow,Real.sq_sqrt hn.le]
    ring
  refine (norm_integral_le_of_norm_le (hi.const_mul b.p.g) (.of_forall h.sample)).trans ?_
  rw [integral_const_mul]
  refine (mul_le_mul hg hb ?_ (by positivity)).trans_eq ?_
  · exact integral_nonneg (fun u => pow_nonneg (zero_le_one.trans (h.point.one_F u)) _)
  · rw [show -(49/100:ℝ) = -(1/2:ℝ) + 1/100 by norm_num,Real.rpow_add hn]
    ring

end Tenth
end Critical.ShortTest.ShortAt
