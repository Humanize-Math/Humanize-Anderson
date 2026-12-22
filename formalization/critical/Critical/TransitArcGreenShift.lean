import Critical.TransitArcGreenPerturb
noncomputable section
namespace Critical.Shield.Method.Vary.Gauge.Board.Green
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal ENNReal InnerProductSpace ContinuousMap
local instance arcCoupleEnergyFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 300000
set_option synthInstance.maxHeartbeats 90000
local notation "UV" => UnitTorusL2
local notation "Op" => UnitTorusOperator
local notation "Fn" => C(UnitTorus, ℝ)
local notation "PT" => UnitTorus × UnitTorus
open Shot.Thermal Tangent Decay
variable {Y : Type} [MeasurableSpace Y] {β τ r κ C D L : ℝ} {a b : Contact Y β}


open Alarm.OffBall.Source
open Spatial (shortCost shortCost_pos)
local notation "μ₀" => (volume : Measure UnitTorus)
local notation "ν₂" => (Measure.prod (μ₀) (μ₀))
local instance arcCoupleVolume : IsProbabilityMeasure (volume : Measure UnitTorus) :=
  ⟨by rw [torusVolume4]; norm_num⟩
variable {w B : ℝ} (ψ : Fn)

theorem Scheme.shift_price (q : Scheme β B) {K : ℝ} (hK : 0 ≤ K) :
    ∀ᶠ N in atTop, ∀ {R : ℝ}, R ≤ N^(1/10000:ℝ) →
      q.price * R * (K*N^(-1/2:ℝ)) ≤ N^(-1/3:ℝ)/2 := by
  filter_upwards [eventually_ge_atTop (1:ℝ),(tendsto_rpow_atTop
    (by norm_num : (0:ℝ) < 1/10)).eventually (eventually_ge_atTop (2*q.price*K))]
    with N hn hl R hr
  have hp := zero_lt_one.trans_le hn
  rw [le_div_iff₀ (by norm_num : (0:ℝ) < 2)]
  calc
    _ = (2*q.price*K)*R*N^(-1/2:ℝ) := by ring
    _ ≤ (2*q.price*K)*N^(1/10000:ℝ)*N^(-1/2:ℝ) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hr
        (mul_nonneg (mul_nonneg (by norm_num) q.price_nn) hK)) (by positivity)
    _ ≤ N^(1/10:ℝ)*N^(1/10000:ℝ)*N^(-1/2:ℝ) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hl (by positivity)) (by positivity)
    _ ≤ _ := by
      rw [←Real.rpow_add hp,←Real.rpow_add hp]
      exact Real.rpow_le_rpow_of_exponent_le hn (by norm_num)

end Critical.Shield.Method.Vary.Gauge.Board.Green
