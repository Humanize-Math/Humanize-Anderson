import Critical.OriginVelocityInsert
import Critical.OriginTapes
import Critical.TransitArcJetPair

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance arcJetLocalInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
local instance arcJetLocalTop : TopologicalSpace.SeparableSpace UnitTorusL2 := separableSpace_unitTorusL2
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
variable {E : Set (ℕ → Ω)}

open scoped ComplexConjugate

local notation "Bloc" => Tangent.Match.Velocity MatrixData
local notation "I" => Grid 4
local notation "e" => torusOperatorMode 1

namespace Room

variable (h : s.Room w)
local notation "D₀" => UnitTorusDomain

theorem jet_distant (v : Input) (z : ℕ → Ω) {x x' : UnitTorus}
    {f g : D₀} (hf : Screen.Supported f (testing R x))
    (hg : Screen.Supported g (testing R x')) (hh : 4*R < dist x x')
    (hl : j ≤ s.grid.k) (hr : Real.sqrt (s.grid.t j) ≤ R) :
    ⟪(f:H),h.jet v s.surface j z (g:H)⟫_ℂ = 0 := by
  have hnn := (Real.sqrt_nonneg _).trans hr
  have h₁ : Inside (f:H) x R := hf
  have h₂ : Inside (g:H) x' R := hg
  induction j with
  | zero =>
    let Q := v.2.1.1 • (1:Field) - h.rawJet v s.surface z
    have hu : Inside (torusMultiplication Q (g:H)) x' R := by
      filter_upwards [h₂,torusMultiplication_coe Q (g:H)] with y hy he hy'
      rw [he,hy hy',mul_zero]
    exact h₁.disjoint hu (by linarith only [hnn,hh])
  | succ i ih =>
    let U := h.jet v s.surface i z
    let Q := h.maskRate i z v U
    change ⟪(f:H),(U+s.update i Q) (g:H)⟫_ℂ = 0
    have hi := ih (Nat.le_of_succ_le hl)
      ((Real.sqrt_le_sqrt ((s.grid.step i hl).1)).trans hr)
    rw [ContinuousLinearMap.add_apply,inner_add_right,show ⟪(f:H),U (g:H)⟫_ℂ = 0 from hi,zero_add]
    exact h₁.disjoint (insert_support s i Q h₂).1 (by linarith only [hr,hh,hnn])

end Room
end Gauge
end Critical.Shield.Method.Vary
