import Critical.SpatialRestartGreenWeight

noncomputable section
namespace Critical.Shield.Method.Vary.Gauge.Board.Green
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal ENNReal InnerProductSpace ContinuousMap
local instance greenHalfFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 300000
set_option synthInstance.maxHeartbeats 90000
local notation "UV" => UnitTorusL2
local notation "Op" => UnitTorusOperator
local notation "Fn" => C(UnitTorus, ℝ)
local notation "PT" => UnitTorus × UnitTorus
open Shot.Thermal Tangent Decay
variable {Y : Type} [MeasurableSpace Y] {β τ r κ C D L : ℝ} {a b : Contact Y β}

variable (x : UnitTorus) 
local notation "ψ" => screeningDistanceWeight x r κ
local notation "ω" => screeningDistanceWeight x r (κ/2)

theorem weight_half (r κ : ℝ) (u : UV) :
    Decay.weight (screeningDistanceWeight x r (κ/2)) 
        (Decay.weight (screeningDistanceWeight x r (κ/2)) u) =
      Decay.weight (screeningDistanceWeight x r κ) u := by
  let d := screeningDistanceWeight x r (κ/2)
  let c := screeningDistanceWeight x r κ
  apply Lp.ext
  filter_upwards [torusMultiplication_coe (unitTorusExponentialWeight d) (Decay.weight d u),
    torusMultiplication_coe (unitTorusExponentialWeight d) u,
    torusMultiplication_coe (unitTorusExponentialWeight c) u] with y hy hu hc
  change Decay.weight d (Decay.weight d u) y = Decay.weight c u y
  rw [hy,hu,hc]
  change ((Real.exp (d y)):ℂ) * (((Real.exp (d y)):ℂ) * u y) = ((Real.exp (c y)):ℂ) * u y
  rw [← mul_assoc,← Complex.ofReal_mul,← Real.exp_add]
  have he : d y + d y = c y := by
    change κ/2/r*_ + κ/2/r*_ = κ/r*_
    ring
  rw [he]

theorem half_norm (u : UV) :
    ‖Decay.weight (ω) u‖^2 ≤ ‖u‖*‖Decay.weight (ψ) u‖ := by
  rw [norm_sq_eq_re_inner (𝕜 := ℂ),← weight_sym,weight_half]
  exact (Complex.re_le_norm _).trans (norm_inner_le_norm _ _)

theorem half_difference (hD : 0 ≤ D) {u v : UV}
    (hu : ‖Decay.weight (ψ) u‖ ≤ L)
    (hv : ‖Decay.weight (ψ) v‖ ≤ L)
    (he : ‖u-v‖ ≤ D*L) :
    ‖Decay.weight (ω) (u-v)‖ ≤ Real.sqrt (2*D)*L := by
  have hL := (norm_nonneg _).trans hu
  have hb : ‖Decay.weight (ψ) (u-v)‖ ≤ 2*L := by
    rw [map_sub,two_mul]
    exact (norm_sub_le _ _).trans (add_le_add hu hv)
  refine le_of_sq_le_sq ((half_norm _ _).trans ?_) (by positivity)
  rw [mul_pow,Real.sq_sqrt (by positivity)]
  exact (mul_le_mul he hb (norm_nonneg _) (by positivity)).trans_eq (by ring)

end Critical.Shield.Method.Vary.Gauge.Board.Green
