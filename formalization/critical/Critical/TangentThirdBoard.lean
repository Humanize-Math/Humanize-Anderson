import Critical.TangentThirdConveyor
import Critical.TangentThirdBalanced
import Critical.AlarmMoveKernel
import Critical.ContactQuarterMedium
import Critical.AlarmTapeShift

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance ovTouchFourthCubicBoardInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
local instance ovTouchFourthCubicBoardTop : TopologicalSpace.SeparableSpace UnitTorusL2 := separableSpace_unitTorusL2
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
open Room
namespace Shot



open Outer
variable (p : s.Shot y) (h : s.Room w)
local notation "c₀" => h.contact p.bound p.arc
local notation "k₀" => s.grid.firstFace y

open RollingNoise.Six Outer.Residual.Touch

open Outer.Start Outer.Modulation
local notation "ν₁" => Seed.product P
local notation "E₀" => h.safe k₀
local notation "X₀" => allowance β A
local notation "D₀" => (q.setup.potential+1)*startFactor B
variable {Y : ℝ} {d₀ : JetSplit φ}

variable {p h} {t : ℝ} {M₀ : (ℕ → Ω) → Op}
local notation "g₀" => h.data.g


local notation "Bloc" => Tangent.Match.Velocity MatrixData
local notation "I" => Grid 4
local notation "e" => torusOperatorMode 1
open Tangent.Cubic (System Slot Price charge)

def angularAction (h : s.Room w) (j : ℕ) : Cubic.Action (ν₀) (Tape j) where
  read := m.restoredTape W φ h.data.i s.grid j
  shift z := Alarm.move z
  meas := m.restoredTape_meas W φ h.data.i s.grid j
  law z := by
    rw [show (ν₀).map (m.restoredTape W φ h.data.i s.grid j) = _ from
      m.restore_law W φ h.data.i s.grid j]
    exact tape_preserving W φ h.data.i m s.grid j z

theorem physical_balanced (p : s.Shot y) (h : s.Room w) (hm : MovingProbes m)
    (σ : ℝ) (X : Bloc) : Cubic.Balanced (ν₀) ((p.channels h σ).channels X) := by
  let r := angularAction h k₀
  let u := h.readTape p.bound p.arc
  have he (z : UnitTorus) (t : Tape k₀) (f : H) :
      u.field (r.shift z t) (torusTranslationIsometry z f) =
        torusTranslationIsometry z (u.field t f) := by
    have hS : u.S = (Real.exp (-u.s))^2 := rfl
    refine Medium.shift (p:=u.medium h.cube t rfl hS)
      (q:=u.medium h.cube (r.shift z t) rfl hS) (transport_matrix h.cube z) ?_ f
    exact (hm.replay s.grid h.symbol s.rolling_good.2.1.1 k₀ h.data.i B h.data.c
      h.data.kinetic z t (transport_matrix h.cube z) k₀).1
  apply r.balanced
  intro i j
  have hu : (((p.channels h σ).channels X) i j).value =
      (fun z => ⟪e i,u.field (r.read z) (e j)⟫_ℂ) := by
    funext z
    exact h.read_exact p.bound p.arc (e i) (e j) z
  rw [hu]
  exact Cubic.Action.mode u.field u.field_meas he i j
end Shot
end Gauge
end Critical.Shield.Method.Vary
