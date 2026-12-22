import Critical.AnnulusRawGrid
import Critical.TransitArcLegMarked
import Critical.TransitArcLegAtlas

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance legSourceAtlasFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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
local instance legSourceAtlasSpace : MeasurableSpace C(UnitTorus, ℝ) := borel _
local instance legSourceAtlasBorel : BorelSpace C(UnitTorus, ℝ) := ⟨rfl⟩

open Channel
open scoped ScoreNoise

open Tangent.Cylindrical.Local


open LinearFlow.Meter Shield.Alarm.OffBall
attribute [local instance] dual

variable [StandardBorelSpace Ω] [Nonempty Ω]
  {Γ I : Type} [MeasurableSpace Γ] {h} (d : h.RawMotion j Γ I)

theorem RawMotion.source_reads (ha : 1 ≤ A) (hj : j ≤ s.grid.k)
    (hu : (motionBudget s:ℝ)*‖h.combined (coord (j+1)) j‖ ≤ (β/2)^2 * Shot.speed m A)
    {V : (ℕ → Ω) → Operator} (he : s.potentialAt j w = V) :
    ∃ c : Shot.Source s V, c.response = d.response j ∧
      Nonempty c.Readouts ∧ StronglyMeasurable (c.b.average c.ρ) := by
  subst V
  obtain ⟨r⟩ := d.swirls ha
  obtain ⟨U,hU,h₁⟩ :=
    d.measures.mean_reader W (d.pairs.stencil j) (ρ:=(d.offset : Measure Γ)) r.charts
  refine ⟨r.actual hj hu,r.response hj hu,?_,?_⟩
  · exact ⟨⟨Channel.readBundle (h.channels j),Channel.readBundle_meas _,
      Channel.readBundle_ae W (h.channels j),U,hU,h₁⟩⟩
  exact (d.measures.measured_raw W (d.pairs.stencil j)).integral_prod_right'
    (ν:=(d.offset : Measure Γ))

end Room
end Gauge
end Critical.Shield.Method.Vary
