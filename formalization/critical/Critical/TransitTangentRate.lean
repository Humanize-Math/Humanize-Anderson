import Critical.TransitTangentMotion

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance transitTangentRateInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 680000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {β N K B J : ℝ} {q : Plan β} {m : Method q.setup}
  {D : Set ℝ}
local notation "State" => Trajectory.Body
open MeanPath
open Trajectory (StripChain Rules)
variable {L M R A c y t : ℝ} {i j : ℕ}
open Trajectory (direction stateBox LocalRay NearLip activeStrip)
open RealAxis (Controlled LawSteps)
local notation "Input" => ℝ × State × State
variable {C α Z : ℝ}


namespace Gauge
variable {w u v : Input} {θ : ℕ → ℝ} {a b : ℕ → Input}
  {s : Gauge W φ m B A}
local notation "ν₀" => (Seed.product P : Measure (ℕ → Ω))


open Critical.Budget RealAxis.HeatSymbol

namespace Shot
variable {D X : ℝ}

private theorem test_price (Z D : ℝ) :
    D * testPrice (Lens.dampRate Z) / time (-(-Critical.Budget.a*Z))^3 =
      D * (16 * ‖Lens.image‖) * Real.exp ((10*tau Critical.Budget.a + 6*Critical.Budget.a)*Z) := by
  rw [testPrice,Lens.dampRate,time,neg_mul Critical.Budget.a,neg_neg,← Real.exp_neg,
    ← Real.exp_nat_mul,← Real.exp_nat_mul,← Real.exp_nat_mul]
  push_cast
  rw [div_eq_mul_inv,← Real.exp_neg]
  conv_lhs =>
    rw [← mul_assoc,← mul_assoc,mul_assoc _ (Real.exp _) (Real.exp _),← Real.exp_add]
  rw [show 2*(-(-5*(tau Critical.Budget.a*Z))) + -(3*(2*(-(Critical.Budget.a*Z)))) =
    (10*tau Critical.Budget.a + 6*Critical.Budget.a)*Z by ring]
  ring

theorem test_discount (hC : 1 ≤ C) (hα : 10*α ≤ tau Critical.Budget.a)
    (hZ : 40 ≤ Z) (hl : 4096 * ‖Lens.image‖ ≤ Z) (ha : Z ≤ A)
    (hd : D ≤ C*Real.exp ((-A/2 + Critical.Budget.a*Z)/4)) :
    D * testPrice (Lens.dampRate Z) / time (-(-Critical.Budget.a*Z))^3 + Real.exp (-A) ≤
      C/4 * Real.exp (-5*α*Z) := by
  rw [test_price]
  let r := (-A/2 + Critical.Budget.a*Z)/4 +
    (10*tau Critical.Budget.a + 6*Critical.Budget.a)*Z
  have hh : 128*‖Lens.image‖ ≤ Real.exp (-5*α*Z - r) := by
    have hu := mul_le_mul_of_nonneg_right hα (show 0 ≤ Z by linarith)
    have ht := Real.add_one_le_exp (-5*α*Z - r)
    unfold r tau Critical.Budget.a at ht ⊢
    unfold tau Critical.Budget.a at hu
    linarith only [ht,hu,hl,hZ,ha]
  have hw : 8 ≤ Real.exp (-5*α*Z - -A) := by
    unfold tau Critical.Budget.a at hα
    linarith only [Real.add_one_le_exp (-5*α*Z - -A),mul_le_mul_of_nonneg_right
      hα (show 0 ≤ Z by linarith),hZ,ha]
  rw [Real.exp_sub,le_div_iff₀ (Real.exp_pos _)] at hh hw
  refine (add_le_add (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right hd (by positivity)) (Real.exp_pos _).le) le_rfl).trans ?_
  rw [show C*Real.exp ((-A/2 + Critical.Budget.a*Z)/4) * (16*‖Lens.image‖) *
         Real.exp ((10*tau Critical.Budget.a + 6*Critical.Budget.a)*Z) =
       C*(16*‖Lens.image‖)*Real.exp r by unfold r; rw [Real.exp_add]; ring]
  linarith only [hw,mul_le_mul_of_nonneg_left hh (show 0 ≤ C by linarith),
    mul_le_mul_of_nonneg_right hC (Real.exp_pos (-5*α*Z)).le]

end Shot
end Gauge
end Critical.Shield.Method.Vary
