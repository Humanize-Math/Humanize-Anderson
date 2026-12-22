import PaperAlignment.CommonPhiScatterIdentity

noncomputable section
namespace Critical.Shield.Prescribed
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter Set Topology
open RealAxis.HeatSymbol Method.Vary Method.Vary.Lens
open Trajectory.FirstContact
open scoped FixedMass NNReal InnerProductSpace
local instance commonPhiSmearVarianceFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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

theorem response_square {T : Type} [MeasurableSpace T] {μ : Measure T}
    [IsProbabilityMeasure μ] {f : T → ℂ}
    (hi : Integrable f μ) (hs : Integrable (fun y => ‖f y‖^2) μ) :
    (∫ y, ‖f y - ∫ z, f z ∂μ‖^2 ∂μ) + ‖∫ z, f z ∂μ‖^2 =
      (∫ y, ‖f y‖^2 ∂μ) := by
  let c := ∫ z, f z ∂μ
  have hh : Integrable (fun y => ⟪c,f y⟫_ℝ) μ := hi.const_inner c
  have he (y) : ‖f y - c‖^2 = ‖f y‖^2 - 2*⟪c,f y⟫_ℝ + ‖c‖^2 := by
    rw [norm_sub_sq_real,real_inner_comm]
  change (∫ y, ‖f y - c‖^2 ∂μ) + ‖c‖^2 = _
  simp_rw [he]
  rw [integral_add (hs.sub' (hh.const_mul 2)) (integrable_const _),
    integral_sub hs (hh.const_mul _),integral_const_mul,integral_inner hi,integral_const,
    measureReal_univ_eq_one,one_smul]
  change _ - 2*⟪c,c⟫_ℝ + _ + _ = _
  rw [real_inner_self_eq_norm_sq]
  ring

end PhiPlane
end Critical.Shield.Prescribed
