import PaperAlignment.CommonPowerMarked
import PaperAlignment.CommonPowerDelta
import PaperAlignment.CommonPowerThree

/-! Spatial localization for a pair of smoothed entries at any fixed width. -/
noncomputable section
namespace Critical.Shield.Reset
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter Set
open Alarm Alarm.Mass Method Method.MeanPath Method.Vary Trajectory.Body
open scoped FixedMass InnerProductSpace ComplexConjugate NNReal ENNReal
local instance commonPowerCostTorusUnit : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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

local instance commonPowerCostTorusProb : IsProbabilityMeasure (volume : Measure UnitTorus) :=
  ⟨by rw [torusVolume4]; norm_num⟩
variable {μ : Measure Ξ} [IsProbabilityMeasure μ] {F H : Ξ → Pair → ℂ}
local notation "ν₄" => (Measure.prod ρ ρ)



variable {G : KineticMatrix} {ε : ℝ}

def variationCost (β : ℝ) := 6*(2*(markCost β)^2+(markCost β)^4)

theorem spread_cost (p v : Reference y) (hv : v.heat = y.a) (hG : matrixCube G (1/8))
    (ha : y.a.ω = matrixSymbol G) (he : 0 ≤ ε) (he' : ε ≤ 1) (hd : ∀ i j, |G i j - p.G i j| ≤ ε)
    (hs : y.S ≤ 1) (ht : 0 < y.S/16) (w z : Space Ω) :
    (∫ u, ‖spread p v w u-spread p v z u‖^2 ∂ρ) ≤
      y.S^6*(variationCost β*ε)*(squareHeat ht (y.field w)+squareHeat ht (y.field z)) := by
  let V := y.field w-y.field z
  have hh (u : Pair) : ‖spread p v w u - spread p v z u‖^2 =
      y.S^6*‖trialKernel (marked p w) (plain y) V u + trialKernel (plain y) (marked p z) V u +
      trialKernel (marked p w) (marked p z) V u‖^2 := by
    rw [spread_formula p v hv,norm_mul,Complex.norm_real,Real.norm_of_nonneg
      (pow_nonneg y.positive.le _),mul_pow,←pow_mul]
  simp_rw [hh]
  rw [integral_const_mul,mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (pow_nonneg y.positive.le _)
  have hg (a : Space Ω) := marked_bound p a hG ha he hd hs ht
  have hm := three_bound (hg w) (plain_bound y hG ha ht) (hg z) V
  have hy : 0 ≤ squareHeat ht (y.field w) + squareHeat ht (y.field z) :=
    add_nonneg (integral_nonneg (fun _ => sq_nonneg _)) (integral_nonneg (fun _ => sq_nonneg _))
  refine hm.trans ((mul_le_mul_of_nonneg_left (square_sub ht _ _) (by positivity)).trans ?_)
  rw [←mul_assoc]
  apply mul_le_mul_of_nonneg_right _ hy
  unfold variationCost
  rw [mul_pow,mul_pow,Real.sq_sqrt he,show (Real.sqrt ε)^4 = ε^2 by
    rw [show (4:ℕ) = 2*2 from rfl,pow_mul,Real.sq_sqrt he]]
  linarith only [mul_le_mul_of_nonneg_left (pow_le_of_le_one he he' (by decide : (2:ℕ) ≠ 0)) (by positivity : 0 ≤ (markCost β)^4)]

end Comparison
end Critical.Shield.Reset
