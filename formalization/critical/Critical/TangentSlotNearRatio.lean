import Critical.TangentSlotNearTransport

noncomputable section
namespace Critical.Shield.Method.Vary.Gauge.Shot.Thermal
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Topology Set
open Decay Tangent.Even Trajectory.Body
open scoped FixedMass NNReal ENNReal InnerProductSpace ContinuousMap
local instance nearRatioInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
local instance nearRatioVolume : IsProbabilityMeasure (volume : Measure UnitTorus) :=
  ⟨by rw [torusVolume4]; norm_num⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 650000

local notation "μ₀" => (volume : Measure UnitTorus)
local notation "ν₂" => (Measure.prod μ₀ μ₀)
local notation "Ends" => UnitTorus × UnitTorus
local notation "H" => UnitTorusL2
local notation "Op" => UnitTorusOperator
local notation "Fn" => C(UnitTorus, ℝ)
variable {t : ℝ} (ht : 0 < t) (T : Op) (a b : Fn)
variable {r κ : ℝ}





variable {Z : Type} [MeasurableSpace Z] {μ : Measure Z} {Y D : ℝ} {M : Z → ℂ}
  {δ R : ℝ}

def legCost (hκ : 0 < κ) (D r t Y R : ℝ) :=
  feeRate hκ*D^2*(r^2/t)^5*Y/(r^2)^3 * quietRate κ R r

theorem legCost_nn (hκ : 0 < κ) (hY : 0 ≤ Y) (hr : 0 < r) (ht : 0 < t) (D R : ℝ) :
    0 ≤ legCost hκ D r t Y R := by
  have hh := feeRate_nn hκ
  have := quietRate_pos κ R r
  unfold legCost
  positivity

include ht in
theorem scale_result {v B : ℝ} (hv : v^2 ≤ t^2)
    (h : Capped μ 128 (fun z => ((t^3:ℝ):ℂ)*M z) B) :
    Capped μ 128 (fun z => ((v^2:ℝ):ℂ)*M z) (t⁻¹*B) := by
  refine h.weighted (inv_nonneg.mpr ht.le) ?_
  filter_upwards with z
  rw [norm_mul,norm_mul,Complex.norm_real,Complex.norm_real,
    Real.norm_of_nonneg (sq_nonneg _),Real.norm_of_nonneg (pow_nonneg ht.le _),
    ←mul_assoc,show t⁻¹*t^3 = t^2 by field_simp;ring]
  exact mul_le_mul_of_nonneg_right hv (norm_nonneg _)

theorem legCost_one (ht : 0 < t) (hr : 0 < r) (hκ : 0 < κ)
    (hy : 0 ≤ Y) (D R : ℝ) :
    t⁻¹ * ((D/t^2*(D/t^2))*(radialCost (half_pos hκ)*r^4*(quietRate κ R r*Y))) ≤
      legCost hκ D r t Y R := by
  have hp := quietRate_pos κ R r
  unfold legCost
  calc
    _ ≤ t⁻¹ * ((D/t^2*(D/t^2))*(feeRate hκ*r^4*(quietRate κ R r*Y))) := by
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
          (le_add_of_nonneg_left (radialCost_nn hκ)) (by positivity)) (by positivity))
        (mul_self_nonneg _)) (by positivity)
    _ = _ := by field_simp;ring

theorem legCost_two (ht : 0 < t) (hr : 0 < r) (hκ : 0 < κ) (D Y R : ℝ) :
    t⁻¹*(2*feeRate hκ*r^4*(D/t^2)^2*Y*quietRate κ R r) =
      2*legCost hκ D r t Y R := by
  unfold legCost
  field_simp
  ring

end Critical.Shield.Method.Vary.Gauge.Shot.Thermal

