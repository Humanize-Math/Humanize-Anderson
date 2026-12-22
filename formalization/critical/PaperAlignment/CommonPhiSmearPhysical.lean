import PaperAlignment.CommonPhiSmearIntegral
import PaperAlignment.CommonPhiLowPhysical

noncomputable section
namespace Critical.Shield.Prescribed
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter Set Topology
open RealAxis.HeatSymbol Method.Vary Method.Vary.Lens
open Trajectory.FirstContact
open scoped FixedMass NNReal InnerProductSpace
local instance commonPhiSmearPhysicalFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 850000
local notation "State" => Trajectory.Body
open Trajectory.Body

variable {β : ℝ} {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier} {q : Seed.Plan β} {m : Method q.setup}
  {B n L s σ : ℝ} {Gₐ : KineticMatrix}
  {a : Gauge W φ m B n} {x v : State}

local notation "Input" => ℝ × State × State
open Method
local notation "P₀" => (Seed.product P : Measure (ℕ → Ω))
local notation "Q₀" => (Method.supply P)

open Tangent VaryMatrix Lifts Tangent.Radii
open scoped ContinuousMap
namespace AnchorSite
variable {i : Cutoff} (p : AnchorSite a i x Gₐ) {θ : ℝ} (fit : Fit n n θ) (hβ : β ≤ 1/100)
local notation "Bloc" => Tangent.Match.Velocity MatrixData
local notation "endIndex" => Tangent.Radii.count n n θ
local notation "rad" => Tangent.Radii.radius n n θ
local notation "ρ₀" => p.interior.phiPlane p.lower p.upper p.matrix

variable {A Cₘ x₀ : ℝ} {M' : KineticMatrix} {c : ℝ}
  (u : AnchorSite a i (center i c M') Gₐ)
  (hs : Delayed.Site a A x₀ Cₘ i c Gₐ M')
local notation "η₀" => u.interior.phiPlane u.lower u.upper u.matrix


open PhiPlane Micro

open Alarm
variable {j : ℕ} (hj : j < terminalFace a) (hj' : j < a.grid.k)
local notation "τ" => a.grid.t (j+1)
local notation "α₀" => matrixHeat Gₐ u.matrix

include hs hj in
/-- Uniform in the true and measuring matrices, with no stationarity or
variance hypothesis. This includes the response at k = 0. -/
theorem physical_trace (hA : 0 ≤ A) (S : Finset (Grid 4)) :
    (∑ k ∈ S, responseWeight (α₀) (τ) k * ((η₀).responseVariance hj' k +
      ‖∫ y, (η₀).responseSlot hj' k y ∂(P₀)‖^2)) ≤ lowCost q*(48*A/n) := by
  obtain ⟨hi,hb⟩ := u.physical_low hs hj hj' hA
  exact ((η₀).response_expectation hj' hi S).trans hb

include hs hj in
theorem physical_frequencies (hA : 0 ≤ A) (S : Finset (Grid 4)) (M : ℝ)
    (hl : ∀ k ∈ S, (τ)*(α₀).ω k ≤ M) :
    (∑ k ∈ S, cutoffGreenSymbol (τ) ((α₀).ω k)^2 * (η₀).responseVariance hj' k)
      ≤ Real.exp (2*M)*(lowCost q*(48*A/n)) := by
  rw [show Real.exp (2*M) = (Real.exp (-(2*M)))⁻¹ by rw [Real.exp_neg,inv_inv],le_inv_mul_iff₀ (Real.exp_pos _),Finset.mul_sum]
  refine le_trans (Finset.sum_le_sum ?_) (u.physical_trace hs hj hj' hA S)
  intro k hk
  have he : Real.exp (-(2*M)) ≤ freeHeatSymbol (τ) ((α₀).ω k)^2 := by
    rw [sq,freeHeatSymbol,←Real.exp_add,Real.exp_le_exp]
    linarith only [hl k hk]
  rw [responseWeight,←mul_assoc]
  have hv : 0 ≤ (η₀).responseVariance hj' k :=
    integral_nonneg (fun _ => sq_nonneg _)
  exact mul_le_mul (mul_le_mul_of_nonneg_right he (sq_nonneg _))
    (le_add_of_nonneg_right (sq_nonneg _)) hv (by positivity)

end AnchorSite
end Critical.Shield.Prescribed
