import PaperAlignment.CommonAnchorRate

/-! Retain the radius and the exponential remainder in the moment estimates. -/
noncomputable section
namespace Critical.Shield.Reset
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter Set
open Alarm Alarm.Mass Method Method.MeanPath Method.Vary Trajectory.Body
open scoped FixedMass InnerProductSpace ComplexConjugate NNReal ENNReal
local instance refFacePriceFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 720000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {β N M K B J C n : ℝ} {q : Plan β} {m : Method q.setup}
  {a : Course (Space Ω) m} {i j : ℕ} {x : Trajectory.Body}

open Trajectory.FirstContact
variable {q' : Plan β} {m' : Method q'.setup} {b : Course (Space Ω) m'} {n' t D η : ℝ} {y z : Contact (Space Ω) β}
  {u v : Space Ω → UnitTorusL2}



open RealAxis RealAxis.HeatSymbol MatrixSmoothing
namespace Comparison
local notation "ρ" => (Measure.prod (volume : Measure UnitTorus) (volume : Measure UnitTorus))
local notation "Pair" => UnitTorus × UnitTorus
variable {σ r γ A : ℝ} (hσ : 0 < σ) (hu : σ ≤ 1)

open TwoLoop.Return.Difference.Fourth
variable {G : KineticMatrix}
variable {U : Reference y} {V : Reference z}


def faceInput (β η M x : ℝ) :=
  x * (heatConstant (1/2)/β)^2 + 2*Real.exp (-(η*M)/20)

def facePrice (E η r M x : ℝ) := r^2*(E*M^24)*(x+Real.exp (-(η*M)/20))

theorem face_input {x : ℝ} (β η M : ℝ) (hx : 0 ≤ x) :
    0 ≤ faceInput β η M x ∧
      faceInput β η M x ≤ anchorConstant β*(x+Real.exp (-(η*M)/20)) := by
  unfold faceInput anchorConstant
  exact ⟨by positivity,by linarith only [hx,mul_nonneg (sq_nonneg (heatConstant (1/2)/β)) (Real.exp_pos (-(η*M)/20)).le]⟩

theorem face_remainder {x : ℝ} (hm : 1 ≤ M) (hη : η ≤ 1) (hg : 1 ≤ γ*M)
    (hx : 0 ≤ x) :
    Real.exp (-(γ/2)*M^2) ≤ M^24*(x+Real.exp (-(η*M)/20)) := by
  have hp := zero_le_one.trans hm
  refine le_trans (Real.exp_le_exp.mpr ?_)
    ((le_add_of_nonneg_left hx).trans (le_mul_of_one_le_left (by positivity)
      (one_le_pow₀ hm)))
  linarith only [hp,mul_le_mul_of_nonneg_right hη hp,mul_le_mul_of_nonneg_right hg hp]

theorem face_variance_rate (β A : ℝ) (hC : 0 ≤ C) (hA : 0 ≤ A)
    {x : ℝ} (hm : 1 ≤ M) (hη : η ≤ 1) (hg : 1 ≤ γ*M) (hx : 0 ≤ x) :
    variancePrice C A γ r M (faceInput β η M x) ≤
      facePrice (2^12*(4*C*anchorConstant β)+2*A) η r M x := by
  have hm' : 0 ≤ M := zero_le_one.trans hm
  have hc := face_remainder hm hη hg hx
  unfold variancePrice facePrice
  rw [mul_assoc (r ^ 2)]
  apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
  exact (add_le_add (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    (face_input β η M hx).2 (by positivity)) (by positivity))
      (mul_le_mul_of_nonneg_left hc (by positivity))).trans_eq (by ring)

theorem face_price_mono {E F x : ℝ} (h : E ≤ F) (hx : 0 ≤ x) :
    facePrice E η r M x ≤ facePrice F η r M x := by
  unfold facePrice
  gcongr

end Comparison
end Critical.Shield.Reset
