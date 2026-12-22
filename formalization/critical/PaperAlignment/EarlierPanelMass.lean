import PaperAlignment.EarlierTrueTable

/-! The two endpoints may have distinct centers. Their exponential weight costs only the volume of a pair of physical cells. -/


noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 1800000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {β N K B J : ℝ} {q : Plan β} {m : Method q.setup}
  {D : Set ℝ}
local notation "State" => Trajectory.Body
open MeanPath
local notation "Input" => ℝ × State × State
namespace Gauge.Board
open scoped ContinuousMap
open Shot.Thermal Shot.Backheat



local notation "H" => UnitTorusL2
variable {r R κ D M E t : ℝ} {x : UnitTorus} {ht : 0 < t} {f g : H}


local instance earlierPanelMassVol : IsProbabilityMeasure (volume : Measure UnitTorus) :=
  ⟨by rw [torusVolume4]; norm_num⟩
local notation "μ₀" => (volume : Measure UnitTorus)
local notation "ν₂" => (Measure.prod μ₀ μ₀)
local notation "PT" => UnitTorus × UnitTorus
local notation "Op" => UnitTorusOperator


theorem earlier_taper_mass (hκ : 0 < κ) (hr : 0 < r) (x : UnitTorus) :
    (∫ y, Real.exp (taperLeg x r κ y)^2 ∂μ₀) ≤ radialCost hκ * r^4 := by
  have hw (y : UnitTorus) :
      Real.exp (taperLeg x r κ y)^2 ≤ Real.exp (-κ * (dist x y / r)) := by
    change Real.exp (-(κ/r)*(2*dist y x/3))^2 ≤ _
    rw [sq,← Real.exp_add,Real.exp_le_exp,dist_comm x y]
    have hg : 0 ≤ κ/r * dist y x := by positivity
    rw [show -κ * (dist y x / r) = -(κ/r*dist y x) by ring]
    linarith only [hg]
  have hi : Continuous (fun y : UnitTorus => Real.exp (-κ * (dist x y / r))) := by fun_prop
  refine le_trans (integral_mono (((taperLeg x r κ).continuous.rexp.pow 2).integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _))
    (hi.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)) hw) ?_
  rw [integral_eq_lintegral_of_nonneg_ae (.of_forall fun _ => (Real.exp_pos _).le)
    hi.aestronglyMeasurable]
  have he := (exists_unitHaar_lintegral_exp_distance_le hκ).choose_spec.2 hr x
  refine (ENNReal.toReal_mono ENNReal.ofReal_ne_top he).trans ?_
  exact (ENNReal.toReal_ofReal (mul_nonneg (radialCost_nn hκ) (pow_nonneg hr.le 4))).le

def earlierPairFee (p : PT) (r κ : ℝ) (u : PT) :=
  Real.exp (taperLeg p.1 r κ u.1)^2 * Real.exp (taperLeg p.2 r κ u.2)^2

theorem earlier_pair_volume (hκ : 0 < κ) (hr : 0 < r) (p : PT) :
    Real.sqrt (∫ u, earlierPairFee p r κ u ∂ν₂) ≤ radialCost hκ * r^4 := by
  have hc := radialCost_nn hκ
  unfold earlierPairFee
  rw [integral_prod_mul (fun y => Real.exp (taperLeg p.1 r κ y)^2)
    (fun y => Real.exp (taperLeg p.2 r κ y)^2),Real.sqrt_le_iff,sq (radialCost hκ*r^4)]
  exact ⟨by positivity, mul_le_mul (earlier_taper_mass hκ hr p.1) (earlier_taper_mass hκ hr p.2)
    (integral_nonneg (fun _ => sq_nonneg _)) (by positivity)⟩

end Gauge.Board
end Critical.Shield.Method.Vary