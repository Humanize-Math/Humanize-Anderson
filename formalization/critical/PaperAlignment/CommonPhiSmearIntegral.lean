import PaperAlignment.CommonPhiSmearTrace
import PaperAlignment.CommonPhiSmearVariance

noncomputable section
namespace Critical.Shield.Prescribed
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter Set Topology
open RealAxis.HeatSymbol Method.Vary Method.Vary.Lens
open Trajectory.FirstContact
open scoped FixedMass NNReal InnerProductSpace
local instance commonPhiSmearIntegralFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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


open Micro
local notation "c₀" => cutoffGreenSymbol (a.grid.t (j+1)) 1

local notation "f₀" => Mass.unitVector
variable {k' : Grid 4}

local notation "weight" => responseWeight (α₀) (τ)
theorem response_slot_square_int
    (hi : Integrable (fun y => smoothed (α₀) (τ) (h.inverseAt hj y)) (P₀)) (k : Grid 4) :
    Integrable (fun y => ‖h.responseSlot hj k y‖^2) (P₀) := by
  refine (hi.const_mul ((weight k)⁻¹)).mono' ?_ (.of_forall fun y => ?_)
  · have hc : Continuous (fun z : ℂ => ‖z‖^2) := by fun_prop
    exact hc.comp_aestronglyMeasurable (h.response_slot_int hj k).aestronglyMeasurable
  · have hh := h.response_trace hj {k} y
    rw [Finset.sum_singleton] at hh
    rw [Real.norm_of_nonneg (sq_nonneg _),
      le_inv_mul_iff₀ (response_weight_pos _ (a.grid.pos _) k)]
    exact hh

theorem response_expectation
    (hi : Integrable (fun y => smoothed (α₀) (τ) (h.inverseAt hj y)) (P₀)) (S : Finset (Grid 4)) :
    (∑ k ∈ S, weight k * (h.responseVariance hj k +
      ‖∫ y, h.responseSlot hj k y ∂(P₀)‖^2)) ≤
      (∫ y, smoothed (α₀) (τ) (h.inverseAt hj y) ∂(P₀)) := by
  let f (k : Grid 4) (y : ℕ → Ω) := weight k * ‖h.responseSlot hj k y‖^2
  have hf (k) : Integrable (f k) (P₀) := (h.response_slot_square_int hj hi k).const_mul _
  refine le_trans (b:=∫ y, ∑ k ∈ S, f k y ∂(P₀)) ?_
    (integral_mono (integrable_finset_sum _ (fun k _ => hf k)) hi (h.response_trace hj S))
  rw [integral_finset_sum _ (fun k _ => hf k)]
  refine le_of_eq (Finset.sum_congr rfl fun k _ => ?_)
  unfold responseVariance f
  rw [response_square (h.response_slot_int hj k) (h.response_slot_square_int hj hi k),
    integral_const_mul]

end PhiPlane
end Critical.Shield.Prescribed
