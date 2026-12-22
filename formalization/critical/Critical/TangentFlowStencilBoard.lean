import Critical.TangentThermalVariation
import Critical.TangentThirdPass
import Critical.TangentFlowAssessment
import Critical.TangentFlowStencilForce

/-! Transport through an annulus in the physical Fourier coordinates. -/
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance tangentFlowStencilBoardFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 520000
set_option synthInstance.maxHeartbeats 120000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {β N K B J : ℝ} {q : Plan β} {m : Method q.setup}
  {D : Set ℝ}
local notation "State" => Trajectory.Body
local notation "Input" => ℝ × State × State
open MeanPath
variable {L R A M y : ℝ} {w u : Input} {s : Gauge W φ m B A} {j : ℕ}
open Tangent
namespace Gauge
local notation "ν₀" => (Seed.product P : Measure (ℕ → Ω))
local notation "e₀" => torusOperatorMode 1 (0:Grid 4)

open VaryMatrix
open scoped ContinuousMap


open Tangent.Cylindrical


open Channel
open Tangent.Cylindrical.Local
open Tangent.Cylindrical.Local.Lattice
open scoped ScoreNoise
open Tangent.Radii
open Lifts (MatrixData)

variable {θ C : ℝ}


open Trajectory (direction)
namespace Board
variable [StandardBorelSpace Ω] [Nonempty Ω]
variable (d : Board s w N θ M)
local notation "endIndex" => Tangent.Radii.count N A θ
local notation "r₀" => Tangent.Radii.radius N A θ 0
local notation "h₀" => d.room.self_of_nhds
local notation "TangentV" => Tangent.Match.Velocity MatrixData


open Tangent.Match


local notation "rad" => Tangent.Radii.radius N A θ
open TwoLoop.Return.Difference
local notation "table₀" => s.table d.fit d.small d.room
local notation "load₀" => d.physicalReadings
variable {g H : ℝ} {X : TangentV}


local notation "rtime" => (fun i => Real.log (rad i))
local notation "indices" => (fun i => Mesh.firstFace (Gauge.grid s) (rtime i))
local notation "history" => Room.records (h₀) (r₀)

local notation "I" => Grid 4

def shiftSymbol (X : TangentV) (l : ℕ) (x : ℝ) (k : I) :=
  (Cubic.avg ν₀ (history X (l+1) x k k).tangent).re -
  (Cubic.avg ν₀ (history X l x k k).tangent).re

/-- Each pair is tested before internal summation, and each jump before
the two orientations of the Fourier characters are averaged. -/
def StencilPass (X : TangentV) (j : ℕ) (g H : ℝ) : Prop :=
  ∃ (D : ℝ) (J : ℕ → ℝ), 0 ≤ D ∧
    Cubic.fare J (indices j) (indices (j+1)) (rtime j) (rtime (j+1)) * Cubic.pairCost D ≤
      N^(1/5000:ℝ)*g*H ∧
    (∀ l ∈ Set.Icc (indices j) (indices (j+1)), ∀ b ∈ s.grid.arc l,
      b ∈ Set.Icc (rtime j) (rtime (j+1)) →
      Cubic.PairCosts ν₀ (Readout.reference (h₀).data) b (history X l b) D) ∧
    ∀ l ∈ Set.Ico (indices j) (indices (j+1)), let x := s.grid.logPoint (l+1)
      Cubic.Stencil (radiusTime x) (J l*D) (d.shiftSymbol X l x)

variable {d} in
omit [StandardBorelSpace Ω] [Nonempty Ω] in
theorem StencilPass.signal (h : d.StencilPass X j g H) (hj : j < endIndex)
    (hm : MovingProbes m) : d.SignalPass X j g H := by
  obtain ⟨D,J,hD,hb,hf,hc⟩ := h
  have ht := Stay.traceMass_nonneg
  refine ⟨Cubic.pairCost D,J,by unfold Cubic.pairCost; positivity,hb,?_,?_⟩
  · intro l hl x hx hy
    have hu := hl.2.trans (s.scheduled d.fit d.small hj).bound
    exact ((hf l hl x hx hy).variation (((h₀).active hu hx).sources
      ((h₀).safe_meas hu) ((h₀).finite_jet d.room hu (forward (r₀) w.2.1.2.1 X))
      ((h₀).records_balanced hm (r₀) X hu hx))).thermal (Alarm.Mass.pos _).le
  intro l hl
  have hn := (hc l hl).positive
  have he : 20480*(J l*D) ≤ J l*Cubic.pairCost D := by
    unfold Cubic.pairCost
    linarith only [mul_nonneg ht hn]
  simp only [Cubic.paired,← map_sub]
  exact ((hc l hl).variation.weaken he (Alarm.Mass.pos _).le).thermal (Alarm.Mass.pos _).le

end Board
end Gauge
end Critical.Shield.Method.Vary


