import Critical.TransitCloudEnvelope

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance transitCloudFactorsInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 680000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {β N K B J : ℝ} {q : Plan β} {m : Method q.setup}
  {D : Set ℝ}
local notation "State" => Trajectory.Body
open MeanPath
local notation "Input" => ℝ × State × State
namespace Gauge
variable {A : ℝ} {s : Gauge W φ m B A} {w : Input} {j : ℕ}


open Shot
namespace Envelope
variable {d : ℕ} {η C ε X : ℝ} (h : Envelope m A d K η C ε X)

include h

theorem size : 0 ≤ regularSize q A d C ∧ regularSize q A d C ≤ X^3 := by
  have hp := q.setup.nonneg
  have hl := q.setup.loss.pos
  have ha := zero_le_one.trans h.length
  have hc := h.preimage
  have hb := q.beta
  have hx : 0 ≤ X := by linarith only [h.large]
  have hr : 0 ≤ regularPrice q A d := by unfold regularPrice; positivity
  unfold regularSize
  refine ⟨by positivity,?_⟩
  have hh : regularPrice q A d + 2 + 2*A^d ≤ 4*X := by
    linarith only [h.count,h.length_ratio,h.large]
  have hu := mul_le_mul hh h.column (by positivity) (by positivity)
  have he := mul_le_mul_of_nonneg_right h.large (sq_nonneg X)
  linarith only [he,hu,h.amount,mul_le_mul_of_nonneg_right h.large hx,hx]

theorem residue : 0 ≤ regularError q A d C ε ∧
    regularError q A d C ε ≤ X^3*Real.exp (-η*A) := by
  have hp := q.setup.nonneg
  have hl := q.setup.loss.pos
  have ha := zero_le_one.trans h.length
  have hc := h.preimage
  have hb := q.beta
  have hx : 0 ≤ X := by linarith only [h.large]
  have hr : 0 ≤ regularPrice q A d := by unfold regularPrice; positivity
  have ht : 0 ≤ leak ⌊A⌋₊ := by unfold leak; positivity
  unfold regularError
  refine ⟨by positivity,?_⟩
  have hh := add_le_add (mul_le_mul h.tail h.column (by positivity) (by positivity)) h.boundary
  refine (mul_le_mul h.count hh (by positivity) hx).trans ?_
  have h₁ : X*(X+1) ≤ X^3 := by
    linarith only [mul_le_mul_of_nonneg_right h.large (sq_nonneg X),
      mul_le_mul_of_nonneg_right h.large hx,hx]
  exact le_trans (le_of_eq (by ring)) (mul_le_mul_of_nonneg_right h₁ (Real.exp_pos _).le)

theorem gain : 1+rowGain m A d C ε ≤ X^6 := by
  have hp := q.setup.nonneg
  have hl := q.setup.loss.pos
  have ha := zero_le_one.trans h.length
  have hc := h.preimage
  have hb := q.beta
  have hx : 1 ≤ X := by linarith only [h.large]
  have hx' := zero_le_one.trans hx
  have ht : 0 ≤ actionPrice q A d := by unfold actionPrice; positivity
  have ht' : actionPrice q A d ≤ X := by
    have hh : 2*actionPrice q A d ≤ X := by
      rw [show 2*actionPrice q A d = regularPrice q A d by
        unfold actionPrice regularPrice; ring]
      exact h.count
    linarith only [ht,hh]
  have hk : C/β+Real.sqrt (ε/(10*q.setup.δ)) ≤ 2*X := by
    linarith only [h.column,h.boundary,h.decay,hx]
  have h₁ := mul_le_mul (mul_le_mul (mul_le_mul h.column hk
    (by positivity) hx') ht' ht (by positivity)) h.response (responseGain_nonneg _) (by positivity)
  have h₂ : 8*X^4 ≤ X^6 :=
    (mul_le_mul_of_nonneg_right h.large (by positivity : 0 ≤ X^4)).trans
      ((le_of_eq (show X*X^4 = X^5 by ring)).trans (pow_le_pow_right₀ hx (by decide)))
  unfold rowGain
  linarith only [h₁,h₂,one_le_pow₀ (n := 4) hx]

end Envelope

end Gauge
end Critical.Shield.Method.Vary
