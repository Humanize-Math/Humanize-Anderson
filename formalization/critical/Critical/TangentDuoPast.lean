import Critical.TangentDuoRow
import Critical.TransitEndMoment

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance duoPastFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 600000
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



variable {h : s.Room w} {D₀ : ℝ}

namespace FlatBoard
variable [StandardBorelSpace Ω] [Nonempty Ω]
variable (b : FlatBoard h θ D₀)
local notation "Ix" => Tag b.grid.cells (annulus A θ)
local notation "Column" => Tangent.Match.Velocity MatrixData
local notation "r₀" => Tangent.Radii.radius A A θ 0
local notation "endIndex" => b.grid.part.count
local notation "level" => fun i => s.grid.firstFace (b.grid.atTime i)
open scoped ENNReal


local notation "last" => s.grid.firstFace (-β*A)


local notation "D₁" => Directions ((last)+1)
local notation "π₁" => coord ((last)+1)
variable {ρ : ℝ} {i j k l : ℕ}

open Even.Pieces Room Board
local instance duoPastSpace : MeasurableSpace C(UnitTorus, ℝ) := borel _
local instance duoPastBorel : BorelSpace C(UnitTorus, ℝ) := ⟨rfl⟩
open scoped Classical

open Shot.Backheat Shot.Thermal Tangent.Even Cubic.Warm
local notation "H₀" => UnitTorusL2
local notation "t₀" => Real.sqrt (s.grid.t (i+1))
local notation "Op" => UnitTorusOperator
variable {γ t c H a : ℝ} {p : Ends} {v : Input} {U : (ℕ → Ω) → Op}
local notation "w₀" => (L*A*Real.exp t)



open Shot
local notation "Z₀" => (ℕ → Ω)
variable {X : Column} {μ : Measure (ℕ → Ω)}


local notation "head₁" => s.grid.firstFace y
local notation "r₁" => A^(θ/2:ℝ)


theorem earlier_measured (k : ℕ) (X : Column) (v : Input) (a : ℝ) (r : s.Shot y) :
    AEStronglyMeasurable (b.earlierMark k X v a r) ((ν₀).restrict (h.safe (head₁))) := by
  let o := h.contact r.bound r.arc
  have hb : StronglyMeasurable o.b.V := by
    have hh := s.potential_meas (s.grid.firstFace y) w
    rw [funext (h.potential (s.grid.firstFace y))] at hh
    exact hh
  have ht := h.jet_mem b.room (by decide : (128:ℕ) ≠ 0) r.bound v
  have hv := (memLp_congr_ae (h.tangentJet_eq b.room r.bound v)).mpr ht
  have hu := (b.terminalMotion k X).moment (by decide : (128:ℕ) ≠ 0) r.bound
  have hm := hv.sub (hu.const_smul (a:ℂ))
  exact (Shot.sandwich_mem o hb (fun z => h.bounded r.bound (restore W z)) hm v.2.1).1

local notation "η₁" => (1/100000000 : ℝ)

/-- A single 128th moment at an earlier time controls the quiet comparison.
The interval index may depend on the time, but is shared by the two readings
at a chart boundary. -/
def ObservedAt (i : ℕ) (X : Column) (v : Input) (a N H ε t : ℝ) : Prop :=
  ∀ r : s.Shot (t-32*Real.log A), ∀ p : Ends, Capped ((ν₀).restrict (h.safe (s.grid.firstFace (t-32*Real.log A)))) 128
    (fun z => Reading.report (h.contact r.bound r.arc).positive (b.earlierMark i X v a r z) p)
    (Real.exp (ε*N^((η₁)/2))*H)

/-- The current and the earlier observations concern only one sample.
There is no coupling condition between the samples. -/
def Lagged (X : Column) (v : Input) (a N H ε : ℝ) : Prop :=
  ∀ k < endIndex, ∀ t ∈ Set.Icc (b.grid.atTime k) (b.grid.atTime (k+1)),
    t ∈ Set.Ico (-A/100) (-β*A) →
    ∃ i ≤ k, b.ObservedAt i X v a N H ε t ∧
      ∀ l ∈ Set.Icc ((level) k) ((level) (k+1)), ∀ (hl : l < s.grid.k) (ht : t ∈ s.grid.arc l)
        (p : Ends), dist p.1 p.2 ≤ 163850*focusRatio m*A*Real.exp t →
          let V := h.terminalLive hl.le ht v ((b.terminalMotion i X).response l) a p
          Capped ((ν₀).restrict (h.safe l)) 4 V (Cubic.Warm.reach N*H/(radiusTime t)^3/4) ∧
          Capped ((ν₀).restrict (h.safe l)) 8 V (Real.exp (β*A/128)*H/(radiusTime t)^3)

end FlatBoard
end Gauge
end Critical.Shield.Method.Vary
