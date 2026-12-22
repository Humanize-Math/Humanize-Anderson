import PaperAlignment.CommonPhiSmearSlot

noncomputable section
namespace Critical.Shield.Prescribed
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter Set Topology
open RealAxis.HeatSymbol Method.Vary Method.Vary.Lens
open Trajectory.FirstContact
open scoped FixedMass NNReal InnerProductSpace
local instance commonPhiSmearTraceFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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

def responseWeight (a : RealAxis.HeatSymbol) (t : ℝ) (k : Grid 4) :=
  freeHeatSymbol t (a.ω k)^2 * cutoffGreenSymbol t (a.ω k)^2

theorem response_weight_pos (a : RealAxis.HeatSymbol) (ht : 0 < s) (k : Grid 4) :
    0 < responseWeight a s k :=
  mul_pos (sq_pos_of_pos (freeHeatSymbol_pos _ _))
    (sq_pos_of_pos (cutoffGreenSymbol_pos ht (a.pos k)))

open private Screen.parseval from Critical.GapSymbol

theorem response_parseval (y : ℕ → Ω) :
    HasSum (fun k => responseWeight (α₀) (τ) k * ‖h.responseSlot hj k y‖^2)
      (smoothed (α₀) (τ) (h.inverseAt hj y)) := by
  have ht := a.grid.pos (j+1)
  have he := Screen.parseval (Mass.heat (α₀) (τ) (fluctuation (τ) (h.inverseAt hj y)))
  refine he.congr_fun ?_
  intro k
  rw [Mass.heat_repr _ ht,h.response_full_coef,norm_mul,norm_mul,
    Complex.norm_real,Real.norm_of_nonneg (freeHeatSymbol_pos _ _).le,
    Complex.norm_real,Real.norm_of_nonneg (cutoffGreenSymbol_pos ht ((α₀).pos k)).le,
    mul_pow,mul_pow,←mul_assoc,responseWeight]

theorem response_trace (S : Finset (Grid 4)) (y : ℕ → Ω) :
    (∑ k ∈ S, responseWeight (α₀) (τ) k * ‖h.responseSlot hj k y‖^2) ≤
      smoothed (α₀) (τ) (h.inverseAt hj y) := by
  have he := h.response_parseval hj y
  rw [←he.tsum_eq]
  exact he.summable.sum_le_tsum S (fun k _ => mul_nonneg
    (response_weight_pos _ (a.grid.pos _) k).le (sq_nonneg _))

end PhiPlane
end Critical.Shield.Prescribed
