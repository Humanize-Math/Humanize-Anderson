import Critical.SpatialRestartOrbitSpin
import Critical.TransitArcLegGridSource
import Critical.TransitPadDirection

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance orbitSourceFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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
local instance orbitSourceSpace : MeasurableSpace C(UnitTorus, ℝ) := borel _
local instance orbitSourceBorel : BorelSpace C(UnitTorus, ℝ) := ⟨rfl⟩

open Channel
open scoped ScoreNoise

open Tangent.Cylindrical.Local


open LinearFlow.Meter Shield.Alarm.OffBall
attribute [local instance] dual

variable [StandardBorelSpace Ω] [Nonempty Ω]
  {Γ I : Type} [MeasurableSpace Γ] {h} (d : h.RawMotion j Γ I)


variable {i n : ℕ}

def tapeEarlier (h : s.Room w) (hi : i ≤ n) : h.Tape n →L[ℝ] h.Tape i where
  toFun := fun x j => x (Pad.index (Nat.succ_le_succ hi) j)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  cont := continuous_pi fun _ => continuous_apply _

theorem RawMotion.early_swirl (ha : 1 ≤ A) (hi : i ≤ j) :
    Nonempty (h.Swirls (coord (j+1)) d.perturb (d.offset : Measure Γ) i) := by
  obtain ⟨r⟩ := d.swirls ha
  refine ⟨⟨r.charts,r.budget,?_⟩⟩
  filter_upwards [r.turns] with t ht p hp
  obtain ⟨c⟩ := ht p hp
  exact ⟨c.push (h.tapeEarlier hi)⟩

theorem RawMotion.earlier_reads (ha : 1 ≤ A) (hi : i ≤ j) (hj : i ≤ s.grid.k)
    (hu : (motionBudget s:ℝ)*‖h.combined (coord (j+1)) i‖ ≤ (β/2)^2 * Shot.speed m A)
    {V : (ℕ → Ω) → Operator} (he : s.potentialAt i w = V) :
    ∃ c : Shot.Source s V, c.response = d.response i ∧
      Nonempty c.Readouts ∧ StronglyMeasurable (c.b.average c.ρ) := by
  subst V
  obtain ⟨r⟩ := d.early_swirl ha hi
  obtain ⟨U,hU,h₁⟩ :=
    d.measures.mean_reader W (d.pairs.stencil j) (ρ:=(d.offset : Measure Γ)) r.charts
  refine ⟨r.actual hj hu,r.response hj hu,?_,?_⟩
  · exact ⟨⟨Channel.readBundle (h.channels i),Channel.readBundle_meas _,
      Channel.readBundle_ae W (h.channels i),U,hU,h₁⟩⟩
  exact (d.measures.measured_raw W (d.pairs.stencil j)).integral_prod_right'
    (ν:=(d.offset : Measure Γ))

end Room
end Gauge
end Critical.Shield.Method.Vary

