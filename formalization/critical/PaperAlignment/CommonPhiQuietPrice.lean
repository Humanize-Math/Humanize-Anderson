import PaperAlignment.CommonPhiQuietMask

noncomputable section
namespace Critical.Shield.Prescribed
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter Set Topology
open RealAxis.HeatSymbol Method.Vary Method.Vary.Lens
open Trajectory.FirstContact
open scoped FixedMass NNReal InnerProductSpace
local instance commonPhiQuietPriceFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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
local notation "f₀" => Mass.unitVector

theorem quiet_values (b : Bank) (hb : m.probes = b.tests) (hH : 4 ≤ m.H) (hd : 6*(δ₀) ≤ 1/4)
    (hj : j ≤ a.grid.k) (ht : a.grid.t j ≤ 2*a.startTime) :
    h.barePrice j = h.barePrice 0 ∧ h.bareSize j = h.bareSize 0 := by
  have he (z : Space Ω) : h.phase j z = h.phase 0 z := by
    refine h.quiet_phase z b hb hH hd hj ?_
    have hc : a.startTime*‖h.phase 0 z‖ ≤ 1/8 := h.allowed.bounded_input z
    refine (mul_le_mul_of_nonneg_right ht (norm_nonneg _)).trans ?_
    linarith only [hc]
  unfold barePrice bareSize
  simp [he]

end PhiPlane
end Critical.Shield.Prescribed
