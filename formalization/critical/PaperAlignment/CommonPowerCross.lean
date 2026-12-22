import PaperAlignment.CommonPowerTest
import PaperAlignment.CommonPowerSquare

/-! Spatial localization for a pair of smoothed entries at any fixed width. -/
noncomputable section
namespace Critical.Shield.Reset
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter Set
open Alarm Alarm.Mass Method Method.MeanPath Method.Vary Trajectory.Body
open scoped FixedMass InnerProductSpace ComplexConjugate NNReal ENNReal
local instance commonPowerCrossTorusUnit : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 420000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {β N M K B J C n : ℝ} {q : Plan β} {m : Method q.setup}
  {a : Course (Space Ω) m} {i j : ℕ} {x : Trajectory.Body}

open Trajectory.FirstContact
variable {b : Course (Space Ω) m} {n' t D η : ℝ} {y z : Contact (Space Ω) β}
  {u v : Space Ω → UnitTorusL2}



open RealAxis RealAxis.HeatSymbol MatrixSmoothing
namespace Comparison
local notation "ρ" => (Measure.prod (volume : Measure UnitTorus) (volume : Measure UnitTorus))
local notation "Pair" => UnitTorus × UnitTorus
variable {σ r γ A : ℝ} (hσ : 0 < σ) (hu : σ ≤ 1)

open Alarm.OffBall.Source Alarm.OffBall.Source.Arc
open Alarm.Mass.Force
variable {Ξ : Type} [MeasurableSpace Ξ]

open Stay.Source.EndpointKernel Cluster

local notation "Quad" => (UnitTorus × UnitTorus) × (UnitTorus × UnitTorus)
variable {L c w : ℝ} {K₀ : Tape j → Pair → ℂ}

open ProbabilityTheory

open Topology
variable {hσ : 0 < σ} {hu : σ ≤ 1} 

local instance commonPowerCrossTorusProb : IsProbabilityMeasure (volume : Measure UnitTorus) :=
  ⟨by rw [torusVolume4]; norm_num⟩
variable {μ : Measure Ξ} [IsProbabilityMeasure μ] {F H : Ξ → Pair → ℂ}
local notation "ν₄" => (Measure.prod ρ ρ)



theorem operator_cross {T : Type*} [Ring T] (A B X U V : T) (hu : U*X*A=U-A) (hv : B*X*V=V-B) :
    (U-A)-(V-B) = U*X*(A-B) + (A-B)*X*V + U*X*(A-B)*X*V := by
  rw [mul_sub,hu,sub_mul,sub_mul,hv,sub_mul,sub_mul,mul_assoc (U*X) B X,
    mul_assoc (U*X) (B*X) V,hv]
  noncomm_ring

local notation "Vec" => (UnitTorus → UnitTorusL2)
variable {f g : Vec} {s : ℝ} {hs : 0 < s}

theorem trial_pair (hf : ProbeBound f hs A) (hg : ProbeBound g hs C) (V : UnitTorusOperator) :
    (∫ p, ‖trialKernel f g V p‖^2 ∂ρ) ≤ A^2*C^2*squareHeat hs V := by
  refine (bound_left hf hg.cont V).trans ((mul_le_mul_of_nonneg_left
    (bound_right (continuous_physicalHeatVector hs) hg V) (sq_nonneg _)).trans_eq ?_)
  rw [←mul_assoc]
  rfl

theorem square_sub (hs : 0 < s) (V W : UnitTorusOperator) :
    squareHeat hs (V-W) ≤ 2*(squareHeat hs V + squareHeat hs W) := by
  have hi (U : UnitTorusOperator) := ((continuous_physicalHeatSmoothedKernel hs U).norm.pow
    2).integrable_of_hasCompactSupport (μ := ρ) (HasCompactSupport.of_compactSpace _)
  unfold squareHeat
  rw [←integral_add (hi V) (hi W),←integral_const_mul]
  refine integral_mono (hi _) (((hi V).add (hi W)).const_mul (2:ℝ)) ?_
  intro p
  let a := physicalHeatSmoothedKernel hs V p
  let b := physicalHeatSmoothedKernel hs W p
  have he : physicalHeatSmoothedKernel hs (V-W) p = a-b := by
    rw [physicalHeatSmoothedKernel,ContinuousLinearMap.sub_apply,inner_sub_right]
    rfl
  change ‖physicalHeatSmoothedKernel hs (V-W) p‖^2 ≤ 2*(‖a‖^2+‖b‖^2)
  rw [he]
  refine (pow_le_pow_left₀ (norm_nonneg _) (norm_sub_le _ _) 2).trans ?_
  nlinarith only [sq_nonneg (‖a‖-‖b‖)]

end Comparison
end Critical.Shield.Reset
