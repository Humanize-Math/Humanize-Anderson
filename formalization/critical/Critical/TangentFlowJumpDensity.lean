import Critical.TangentFlowJumpMask

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance ovNextPhysicalJumpDensityInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
local instance ovNextPhysicalJumpDensityTop : TopologicalSpace.SeparableSpace UnitTorusL2 := separableSpace_unitTorusL2
set_option maxHeartbeats 520000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {β N K B J : ℝ} {q : Plan β} {m : Method q.setup}
  {D : Set ℝ}
local notation "State" => Trajectory.Body
local notation "Input" => ℝ × State × State
open MeanPath
variable {L R A M y : ℝ} {w u : Input} {s : Gauge W φ m B A} {j : ℕ}

open Trajectory (activeStrip stateBox Rules direction velocities)
variable {n : ℕ} {C : ℝ}

open Tangent Tangent.Match Tangent.Radii
open Lifts (MatrixData)
open Trajectory.Chart (moveCost)
variable {θ g a b d : ℝ} {T : Readings MatrixData}

open Tangent.Origin TwoLoop.Physical

namespace Gauge



local notation "ν₀" => (Seed.product P : Measure (ℕ → Ω))
local notation "Op" => UnitTorusOperator
local notation "H" => UnitTorusL2
variable {v : Input} {σ ρ κ τ : ℝ}




open Outer.Residual
variable {E : Set (ℕ → Ω)} {x x' : UnitTorus} 



open scoped ComplexConjugate

local notation "Bloc" => Tangent.Match.Velocity MatrixData
local notation "I" => Grid 4
local notation "e" => torusOperatorMode 1

open scoped ContinuousMap
local notation "ν" => (volume : Measure UnitTorus)

def cutAt (s : Gauge W φ m B A) (j : ℕ) :=
  Screen.CutHeat.operator (div_pos (s.grid.pos (j+1)) (sq_pos_of_pos s.rolling_good.2.1.1))
    (Seed.χ_measurable (s.grid.t (j+1))) (Seed.χ_range (s.grid.t (j+1)))

def inserted (s : Gauge W φ m B A) (j : ℕ) (Q : C(UnitTorus,ℝ)) (x y : H)
    (z : UnitTorus) : ℂ :=
  ((q.setup.M / s.grid.t (j+1) : ℝ):ℂ) *
    ((Q z:ℂ) * ⟪(s.cutAt j x) z,(s.cutAt j y) z⟫_ℂ)

theorem inserted_ae (s : Gauge W φ m B A) (j : ℕ) (Q : C(UnitTorus,ℝ)) (x y : H) :
    s.inserted j Q x y =ᵐ[ν] fun z => ((q.setup.M / s.grid.t (j+1) : ℝ):ℂ) *
      ⟪(s.cutAt j x) z,Screen.multiplication Q (s.cutAt j y) z⟫_ℂ := by
  let g : C(UnitTorus,ℂ) := ⟨fun y => (Q y:ℂ),Complex.continuous_ofReal.comp Q.continuous⟩
  filter_upwards [torusMultiplication_coe g (s.cutAt j y)] with z hz
  change _ = _ * ⟪(s.cutAt j x) z,torusMultiplication g (s.cutAt j y) z⟫_ℂ
  rw [hz,← smul_eq_mul (g z),inner_smul_right]
  rfl

theorem inserted_integrable (s : Gauge W φ m B A) (j : ℕ) (Q : C(UnitTorus,ℝ)) (x y : H) :
    Integrable (s.inserted j Q x y) ν :=
  ((L2.integrable_inner (s.cutAt j x) (Screen.multiplication Q (s.cutAt j y))).const_mul
    ((q.setup.M / s.grid.t (j+1) : ℝ):ℂ)).congr (s.inserted_ae j Q x y).symm

theorem inserted_value (s : Gauge W φ m B A) (j : ℕ) (Q : C(UnitTorus,ℝ)) (x y : H) :
    (∫ z, s.inserted j Q x y z ∂ν) = ⟪x,s.update j Q y⟫_ℂ := by
  change _ = ⟪x,Screen.correction q.setup.M (s.grid.t (j+1)) (s.cutAt j)
    (Screen.multiplication Q) y⟫_ℂ
  rw [integral_congr_ae (s.inserted_ae j Q x y),integral_const_mul,
    Screen.correction,ContinuousLinearMap.smul_apply,inner_smul_right,
    ContinuousLinearMap.mul_apply,ContinuousLinearMap.mul_apply,
    ContinuousLinearMap.adjoint_inner_right,L2.inner_def]

theorem inserted_norm (s : Gauge W φ m B A) (j : ℕ) (Q : C(UnitTorus,ℝ))
    (x y : H) (z : UnitTorus) :
    ‖s.inserted j Q x y z‖ = |q.setup.M/s.grid.t (j+1)| *
      (|Q z| * (‖(s.cutAt j x) z‖ * ‖(s.cutAt j y) z‖)) := by
  simp only [inserted, RCLike.inner_apply, norm_mul, Complex.norm_real,Real.norm_eq_abs,
    RCLike.norm_conj]
  rw [mul_comm ‖(s.cutAt j y) z‖]

theorem inserted_zero (s : Gauge W φ m B A) (j : ℕ) (Q : C(UnitTorus,ℝ))
    (x y : H) {z : UnitTorus} (hz : Q z = 0) : s.inserted j Q x y z = 0 := by
  simp [inserted,hz]

end Gauge
end Critical.Shield.Method.Vary
