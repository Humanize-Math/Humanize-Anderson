import PaperAlignment.DampedPoints
import Critical.TransitHeatDiscount

/-! The detector height n⁻⁷⁰ and every fixed bounded set of tests. -/
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance scalarDiscountInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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


open Tangent
namespace Shot

variable {σ D : ℝ} {f : UnitTorusL2}

theorem detector_inputs (M : ℝ) :
    ∀ᶠ A : ℝ in atTop, ∀ {n : ℝ}, 1 ≤ n → n ≤ 4*A →
      0 < (n^70)⁻¹ ∧ (((n^70)⁻¹)⁻¹)^2 ≤ Real.exp (A/1000) ∧ M^2 ≤ Real.exp (A/1000) := by
  filter_upwards [Room.polynomial_margin ((4:ℝ)^140) 140 (by norm_num : -(1:ℝ)/1000 < 0),
    eventually_ge_atTop (1000*M^2)] with A hp ha
  intro n hn hu
  have hn' := zero_lt_one.trans_le hn
  refine ⟨by positivity,?_,?_⟩
  · rw [inv_inv,← pow_mul]
    rw [neg_zero,zero_mul,Real.exp_zero,mul_one,show -(-1/1000)*A = A/1000 by ring] at hp
    exact (pow_le_pow_left₀ hn'.le hu (70*2)).trans (by rw [mul_pow];exact hp)
  · linarith only [ha,Real.add_one_le_exp (A/1000)]

theorem detector_discount (hA : 1000 ≤ A) (hz : Z ≤ A)
    (hb : 16*(1+8/β)^2 ≤ A/1000) (hd : D ≤ Real.exp (-A/9))
    (hf : ‖f‖^2 ≤ Real.exp (A/1000)) (hσ : (σ⁻¹)^2 ≤ Real.exp (A/1000)) :
    D * Lens.Scalar.fee β σ f / radiusTime (-Critical.Budget.a*Z)^3 + Real.exp (-A) +
      5*Real.exp (-A) ≤ Real.exp (-A/100) := by
  have hp := Mass.pos (-Critical.Budget.a*Z)
  have he : Lens.Scalar.fee β σ f ≤ Real.exp (3*A/1000) := by
    have hu := hb.trans (show A/1000 ≤ Real.exp (A/1000) by
      linarith only [Real.add_one_le_exp (A/1000)])
    rw [show 3*A/1000 = A/1000 + (A/1000 + A/1000) by ring,Real.exp_add,Real.exp_add]
    exact mul_le_mul hf (mul_le_mul hu hσ (sq_nonneg _) (Real.exp_pos _).le)
      (by unfold Lens.Pin.fee;positivity) (Real.exp_pos _).le
  have hu : D * Lens.Scalar.fee β σ f / radiusTime (-Critical.Budget.a*Z)^3 ≤
      Real.exp (-A/25) := by
    refine (div_le_div_of_nonneg_right (mul_le_mul hd he (scalarFee_nonneg _ _ _)
      (Real.exp_pos _).le) (pow_nonneg hp.le 3)).trans ?_
    rw [radiusTime,← Real.exp_nat_mul,← Real.exp_nat_mul,← Real.exp_add,← Real.exp_sub,
      Real.exp_le_exp,Critical.Budget.a]
    push_cast
    linarith only [hA,hz]
  have hw : Real.exp (-A) ≤ Real.exp (-A/25) :=
    Real.exp_le_exp.mpr (by linarith only [hA])
  have h₇ : 7 * Real.exp (-A/25) ≤ Real.exp (-A/100) := by
    rw [← le_div_iff₀ (Real.exp_pos _),← Real.exp_sub]
    linarith only [hA,Real.add_one_le_exp (-A/100 - -A/25)]
  linarith only [hu,hw,h₇]

end Shot
end Gauge
end Critical.Shield.Method.Vary
