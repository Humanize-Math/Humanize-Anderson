import Critical.TangentThermalMoment

noncomputable section
namespace Critical.Shield.Method.Vary.Gauge.Shot.Thermal
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Topology Set
open Decay Tangent.Even
open scoped FixedMass NNReal ENNReal InnerProductSpace ContinuousMap
local instance thermalRadiusInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
local instance thermalRadiusVolume : IsProbabilityMeasure (volume : Measure UnitTorus) :=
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

theorem weight_cancel (u : H) :
    Decay.weight (-a) (Decay.weight a u) = u := by
  apply Lp.ext
  filter_upwards [torusMultiplication_coe (unitTorusExponentialWeight (-a)) (Decay.weight a u),
    torusMultiplication_coe (unitTorusExponentialWeight a) u] with x hx hy
  rw [hx,hy]
  change ((Real.exp (-a x)):ℂ) * (((Real.exp (a x)):ℂ) * u x) = u x
  rw [← mul_assoc,← Complex.ofReal_mul,← Real.exp_add,neg_add_cancel,Real.exp_zero,
    Complex.ofReal_one,one_mul]

def radialCost (hκ : 0 < κ) :=
  (exists_unitHaar_lintegral_exp_distance_le hκ).choose

theorem radialCost_nn (hκ : 0 < κ) : 0 ≤ radialCost hκ :=
  (exists_unitHaar_lintegral_exp_distance_le hκ).choose_spec.1

theorem radial_mass (hκ : 0 < κ) (hr : 0 < r) (hu : r ≤ 1) (x : UnitTorus) :
    mass (radial x r κ) ≤ radialCost hκ * r^4 := by
  have hw (y : UnitTorus) :
      Real.exp (radial x r κ y)^2 ≤ Real.exp (-κ * (dist x y / r)) := by
    change Real.exp (-screeningDistanceWeight x r κ y)^2 ≤ _
    rw [sq,← Real.exp_add,Real.exp_le_exp,dist_comm x y]
    have hh := (screeningDistanceWeight_bounds x y hr hu hκ.le).1
    have hg : 0 ≤ κ/r * dist y x := by positivity
    rw [show -κ * (dist y x / r) = -(κ/r*dist y x) by ring]
    linarith only [hh,hg]
  have hi : Continuous (fun y : UnitTorus => Real.exp (-κ * (dist x y / r))) := by fun_prop
  refine le_trans (integral_mono (((radial x r κ).continuous.rexp.pow 2).integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _))
    (hi.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)) hw) ?_
  rw [integral_eq_lintegral_of_nonneg_ae (.of_forall fun _ => (Real.exp_pos _).le)
    hi.aestronglyMeasurable]
  have he := (exists_unitHaar_lintegral_exp_distance_le hκ).choose_spec.2 hr x
  refine (ENNReal.toReal_mono ENNReal.ofReal_ne_top he).trans ?_
  exact (ENNReal.toReal_ofReal (mul_nonneg (radialCost_nn hκ) (pow_nonneg hr.le 4))).le

end Critical.Shield.Method.Vary.Gauge.Shot.Thermal
