import Critical.TransitFreezeDiscount
import Critical.TransitMidLength
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance transitMidCostInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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


open Critical.Budget RealAxis.HeatSymbol Seed.View
namespace Shot

private theorem mid_price_formula (Z D : ℝ) :
    D * stillPrice β (Lens.dampRate Z) / time (-(-Critical.Budget.a*Z))^3 =
      D * (16 * (‖Lens.image‖ * (1+8/β)^2)) * Real.exp ((10*tau Critical.Budget.a + 6*Critical.Budget.a)*Z) := by
  rw [stillPrice,Lens.Pin.fee,Lens.dampRate,time,neg_mul Critical.Budget.a,neg_neg,← Real.exp_neg,
    ← Real.exp_nat_mul,← Real.exp_nat_mul,← Real.exp_nat_mul]
  push_cast
  rw [div_eq_mul_inv,← Real.exp_neg]
  rw [show D * (‖Lens.image‖ * (16 * (1 + 8/β)^2 *
      Real.exp (2*(-(-5*(tau Critical.Budget.a*Z)))))) *
      Real.exp (-(3*(2*(-(Critical.Budget.a*Z)))) ) =
      D * (16 * (‖Lens.image‖ * (1+8/β)^2)) * (Real.exp (2*(-(-5*(tau Critical.Budget.a*Z)))) *
      Real.exp (-(3*(2*(-(Critical.Budget.a*Z)))))) by ring,← Real.exp_add]
  rw [show 2*(-(-5*(tau Critical.Budget.a*Z))) + -(3*(2*(-(Critical.Budget.a*Z)))) =
    (10*tau Critical.Budget.a + 6*Critical.Budget.a)*Z by ring]


private theorem mid_discount {D K E : ℝ} (hb : 0 < β) (hu : β ≤ 1) (ha : 4 ≤ A)
    (hk : 0 ≤ K) (hn : 2*K ≤ β*A)
    (he : E ≤ (7000000*β)*A)
    (hd : D ≤ Real.exp (-(8000000*β)*A)) :
    D*K*Real.exp E + Real.exp (-A) ≤ Real.exp (-(β/20)*A) := by
  let r := -(8000000*β)*A + E
  have hp := mul_pos hb (by linarith only [ha] : 0 < A)
  have hc : 2*K ≤ Real.exp (-(β/20)*A - r) := by
    have := Real.add_one_le_exp (-(β/20)*A-r)
    unfold r at this
    linarith only [this,he,hp,hn]
  have hw : 2 ≤ Real.exp (-(β/20)*A - -A) := by
    linarith only [Real.add_one_le_exp (-(β/20)*A - -A),ha,
      mul_le_mul_of_nonneg_right hu (by linarith only [ha] : 0 ≤ A)]
  rw [Real.exp_sub,le_div_iff₀ (Real.exp_pos _)] at hc hw
  refine (add_le_add (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right hd hk) (Real.exp_pos _).le) le_rfl).trans ?_
  rw [mul_comm _ K,mul_assoc K,← Real.exp_add]
  change K*Real.exp r + _ ≤ _
  linarith only [hc,hw]

def midCap (β : ℝ) :=
  max (2*(1+8/β)^2) (2*(16 * (‖Lens.image‖ * (1+8/β)^2)))

theorem mid_damped_price {D : ℝ} (hb : 0 < β) (hu : β ≤ 1) (ha : 4 ≤ A)
    (hn : midCap β ≤ β*A) (hd : D ≤ Real.exp (-(8000000*β)*A)) :
    let Z := midway β A
    D*stillPrice β (Lens.dampRate Z)/time (-(-Critical.Budget.a*Z))^3 +
      Real.exp (-A) ≤ Real.exp (-(β/20)*A) := by
  intro Z
  rw [mid_price_formula]
  apply mid_discount hb hu ha (by positivity) ((le_max_right _ _).trans hn) _ hd
  unfold Z midway tau Critical.Budget.a
  linarith only [mul_pos hb (by linarith only [ha] : 0 < A)]

theorem mid_scalar_price {D : ℝ} (hb : 0 < β) (hu : β ≤ 1) (ha : 4 ≤ A)
    (hn : midCap β ≤ β*A) (hy : -2*β*A ≤ y)
    (hd : D ≤ Real.exp (-(8000000*β)*A)) :
    D*(1+8/β)^2/time (-y)^3 + Real.exp (-A) ≤ Real.exp (-(β/20)*A) := by
  rw [time,← Real.exp_nat_mul,← Real.exp_nat_mul,div_eq_mul_inv,← Real.exp_neg]
  push_cast
  apply mid_discount hb hu ha (by positivity) ((le_max_left _ _).trans hn) _ hd
  linarith only [hy,mul_pos hb (by linarith only [ha] : 0 < A)]

end Shot
end Gauge
end Critical.Shield.Method.Vary
