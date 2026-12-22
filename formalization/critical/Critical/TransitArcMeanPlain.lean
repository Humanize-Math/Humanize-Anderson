import Critical.TransitArcMeanCorrect

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance arcMeanPlainFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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

namespace Room

variable (h : s.Room w)
local instance arcMeanPlainSpace : MeasurableSpace C(UnitTorus, ℝ) := borel _
local instance arcMeanPlainBorel : BorelSpace C(UnitTorus, ℝ) := ⟨rfl⟩

open Channel
open scoped ScoreNoise

open Tangent.Cylindrical.Local


open LinearFlow.Meter Shield.Alarm.OffBall
attribute [local instance] dual


variable [StandardBorelSpace Ω] [Nonempty Ω]
  {Γ I : Type} [MeasurableSpace Γ] {x : State}
  {α β₀ : ℝ} {a L₀ a₀ : Coordinates.Kinetic} {t ξ σ κ C D₀ : ℝ} {Y : (ℕ → Ω) → Operator}
  {p : Seed.Cover (Real.sqrt t)} {hr : 0 < t/512}


open LinearFlow.Meter.Trace.Growth
local notation "τ" => RealAxis.HeatSymbol.time


open Coordinates




variable {δ : ℝ}


def PlainBalance (b : Modes.Sample (ℕ → Ω)) (P : ProbabilityMeasure Ω)
    (t : ℝ) (a x : Coordinates.Kinetic) (Y : (ℕ → Ω) → Operator)
    (L : Coordinates.Kinetic) (σ ε : ℝ) : Prop :=
  ∀ l m, |LinearFlow.Meter.cosine (LinearFlow.Meter.mean (Seed.product P : Measure (ℕ → Ω))
    (LinearFlow.Meter.signal t x (LinearFlow.Meter.moved b t a Y x)) +
      metricSymbol (σ • L)) l m| ≤ ε*σ/4

theorem PlainBalance.physical {h : s.Room (-A,x,0)} {ε : ℝ}
    (d : h.RawMotion j Γ I) (hw : SourceWindow s) (hj : j ≤ s.grid.k)
    (hf : Secure (s.gridPhase j x) t (kinetic x) M) (ha : Secure (s.gridPhase j x) t a K)
    (q₀ : KernelReader W Y)
    (e : PlainBalance (s.gridPhase j x) P t a (kinetic x) Y L₀ σ ε) :
    PhysicalBalance d t a Y L₀ σ ε := by
  obtain ⟨d₀,he,_⟩ := d.source_reads hw.1 hj (hw.2 h _ hj) (h.phase_potential _)
  have heq : d₀.corrected (s.gridPhase j x) t a Y = d.marked t a Y := by
    rw [Shot.Source.corrected,he]
    rfl
  have hc : StronglyMeasurable (s.gridPhase j x).V := by
    rw [← h.phase_potential]
    exact s.potential_meas _ _
  have hmean := d₀.corrected_physical hc rfl ha hf
    (q₀.move (h.kernelReader hj hf) hf a).integrable
  rw [heq] at hmean
  intro l m
  unfold RawMotion.net
  rw [hmean]
  exact e l m

end Room
end Gauge
end Critical.Shield.Method.Vary
