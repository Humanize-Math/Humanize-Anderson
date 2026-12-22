import PaperAlignment.CommonPhiConeSlope

noncomputable section
namespace Critical.Shield.Prescribed
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter Set Topology
open RealAxis.HeatSymbol Method.Vary Method.Vary.Lens
open Trajectory.FirstContact
open scoped FixedMass NNReal InnerProductSpace
local instance commonPhiConeAverageFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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

open Tangent VaryMatrix
open scoped ContinuousMap
open Alarm Selection
open scoped ComplexConjugate
namespace PhiPlane
variable {hₐ : matrixCube Gₐ (1/8)} {w : Input} {j : ℕ} (h : PhiPlane a hₐ w)
  (hj : j < a.grid.k) (z : Space Ω)
local notation "τ" => a.grid.t (j+1)
local notation "δ₀" => 10*q.setup.δ
local notation "α₀" => matrixHeat Gₐ hₐ

variable {α J D : ℝ} {M k : ℕ} {ha : 0 < α} {l : Direct.List} {E : ℕ → ℕ → ℝ}

open Gauge.Shot (channel)
variable {κ C η : ℝ}


variable {R : (ℕ → Ω) → UnitTorusOperator} {r c : ℝ}
theorem Weighted.integral (hi : Integrable R (P₀)) (hw : ∀ z, Weighted (R z) κ r c) :
    Weighted (∫ z, R z ∂(P₀)) κ r c := by
  intro u
  have hi' : Integrable (fun z => R z u) (P₀) :=
    (ContinuousLinearMap.apply ℂ UnitTorusL2 u).integrable_comp hi
  rw [ContinuousLinearMap.integral_apply hi,
    ← (localWeight κ r).integral_comp_comm hi']
  refine (norm_integral_le_of_norm_le (integrable_const
    (c * ‖localWeight κ r u‖)) (.of_forall fun z => hw z u)).trans_eq ?_
  rw [integral_const,measureReal_univ_eq_one,one_smul]

theorem weighted_means (hc : 0 ≤ c) (hw : ∀ z, Weighted (h.inverseAt hj z) κ r c) :
    Weighted (h.faceMean hj.le (arcEnd a j)) κ r c ∧
    Weighted (h.faceSecond hj) κ r (c^2) := by
  have he : h.faceMean hj.le (arcEnd a j) = ∫ z, h.inverseAt hj z ∂(P₀) := by
    rw [h.inverseAt_eq]
    rfl
  rw [he]
  refine ⟨Weighted.integral (h.inverseAt_integrable hj) hw,
    Weighted.integral (h.faceSecond_integrable hj) ?_⟩
  intro z u
  rw [sq,mul_assoc]
  exact (hw z _).trans (mul_le_mul_of_nonneg_left (hw z u) hc)

end PhiPlane
end Critical.Shield.Prescribed
