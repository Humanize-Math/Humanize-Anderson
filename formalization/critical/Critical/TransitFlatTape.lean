import Critical.TransitMidNatural
import Critical.AnnulusGridMoments
import Critical.TangentFlatInput
import Critical.PivotRows

/-! The tangent with a fixed cutoff is read at the actual faces used by the
level curve. Its terminal face has a prescribed mass, without prescribing
the terminal covariance or kinetic matrix. -/
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance flatTapeInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 390000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {β N K B J : ℝ} {q : Plan β} {m : Method q.setup}
  {D : Set ℝ}
local notation "State" => Trajectory.Body
open MeanPath
open Trajectory (StripChain Rules)
variable {L M R A c y t : ℝ} {i j : ℕ}
open Trajectory (direction stateBox LocalRay NearLip activeStrip)
open RealAxis (Controlled LawSteps)
local notation "Input" => ℝ × State × State
variable {C α Z : ℝ}


namespace Gauge
variable {w u v : Input} {θ : ℕ → ℝ} {a b : ℕ → Input}
  {s : Gauge W φ m B A}
local notation "ν₀" => (Seed.product P : Measure (ℕ → Ω))


open Tangent Tangent.Match
open Lifts (MatrixData)
variable [StandardBorelSpace Ω] [Nonempty Ω]

variable {Γ I : Type} [MeasurableSpace Γ] {h : s.Room w} {U Y : ℝ} {e : State}
local notation "Column" => Tangent.Match.Velocity MatrixData

structure FlatTape (h : s.Room w) (Γ I : Type) [MeasurableSpace Γ] where
  plan : Tangent.Budget
  coupling : plan.g = w.2.1.2.1
  large : 1 ≤ A
  start : ℝ
  length : Real.exp (-2*A) ≤ start
  atTime : ℕ → ℝ
  first : atTime 0 = Real.log start
  last : atTime plan.J = -β*A
  ordered : MonotoneOn atTime (Iic plan.J)
  shot : ∀ i, s.Shot (atTime i)
  around : ∀ᶠ u in 𝓝 w, s.Room u
  motion : ∀ i, Column → h.GridMotion (s.grid.firstFace (atTime i)) Γ I
  bound : ∀ i X, ∃ M : ℝ, 0 ≤ M ∧ ∀ l t x, |(motion i X).measures.G l t x| ≤ M

namespace FlatTape
variable (d : FlatTape h Γ I)

def depth (i : ℕ) (X : Column) :=
  (d.shot i).blockNorm h d.start X ((d.motion i X).response (s.grid.firstFace (d.atTime i)))

def rows (b : Bounds) : Readings MatrixData where
  m i := (d.shot i).massRow h d.around d.start
  b i := (d.shot i).varianceRow h d.around d.start
  z i := (d.shot i).kineticRow h d.around d.start
  D i X := (d.depth i X).toReal
  U := b.U
  F := b.F

theorem finite (i : ℕ) (X : Column) : d.depth i X ≠ ⊤ := by
  let k := Room.GridMotion.endBlock (d.shot i) h d.start d.around d.large (d.motion i) (d.bound i)
  exact (d.shot i).blockNorm_finite h (k.moment X)

theorem measured (b : Bounds) (X : Column) (i : ℕ) (hi : i ≤ d.plan.J) :
    d.depth i X ≤ ENNReal.ofReal (((d.rows b).series X).largest d.plan.J) := by
  exact (ENNReal.ofReal_toReal (d.finite i X)).ge.trans
    (ENNReal.ofReal_le_ofReal (((d.rows b).series X).le_largest hi))

end FlatTape

end Gauge
end Critical.Shield.Method.Vary
