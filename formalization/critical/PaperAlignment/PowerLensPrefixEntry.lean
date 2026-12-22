import PaperAlignment.PowerLensPrefixAll
import PaperAlignment.PowerLensIncoming
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance pcLensPrefixEntryFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 1300000
set_option maxRecDepth 3500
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


open scoped ENNReal



local notation "Op" => UnitTorusOperator
local notation "PT" => UnitTorus × UnitTorus



open Even
variable {κ : ℝ}

open Alarm.OffBall
local notation "ind" => level s N θ
variable {χ ρ c u v : ℝ}


open Cubic.Feed (duoScale)
open Shot.Backheat Room FreeSum

set_option Elab.async false

open scoped ProbabilityTheory
variable {δ : ℝ} (hδ : 0 < δ)

theorem short_entry_scheduled (hj : j < endIndex) (X : TangentV) (p : PT) :
    let e := s.scheduled d.fit d.small hj.le
    d.shortEntry hδ hj X p = d.shortRowEntry hδ hj.le X e.bound e.arc p := by
  intro e
  funext z
  rw [shortEntry,shortRowEntry,d.runningRow_block hj.le X e]
  rfl

theorem prefix_entry (hj : j < endIndex) (X : TangentV) (hr : Regime C N θ) (p : PT) :
    ∀ᵐ z ∂(ν₀).prod ν₀, d.shortEntry hδ hj X p (prefixJoin (level s N θ j) z) =
      d.shortEntry hδ hj X p z.1 := by
  let e := s.scheduled d.fit d.small hj.le
  rw [d.short_entry_scheduled hδ hj X p]
  exact d.prefix_short_all hδ hj.le X e.bound e.arc (fun i hi => d.level_le hj.le hi.le hr) p

theorem short_incoming_transfer {C₀ K₁ E : ℝ} (hj : j < endIndex) (X : TangentV)
    (hr : Regime C₀ N θ)
    (h : ∀ p : PT,
      let V := d.shortEntry hδ hj X p
      Bound ν₀ 128 V (N^C*H) ∧ ∀ u : ℝ, 0 < u →
        let S := C*N^C*Real.exp (-c*u)*H + Real.exp (-K₁*N)*E
        (u*rad j < dist p.1 p.2 → Bound ν₀ 128 V S) ∧
        (dist p.1 p.2 ≤ (u/8)*rad j →
          Bound ν₀ 128 (fun z => V z - (ν₀)[V | (rawInfo W (testing (u*rad j) p.1)).space] z) S)) :
    d.ShortIncoming hδ hj X C c K₁ H E := by
  refine ⟨fun p => (h p).1,fun u hu p => ((h p).2 u hu).1,?_⟩
  intro u hu p hp
  exact prefix_slice (by decide : (128:ℕ) ≠ 0) (d.prefix_entry hδ hj X hr p)
    stronglyMeasurable_condExp.measurable (((h p).2 u hu).2 hp)

omit [StandardBorelSpace Ω] [Nonempty Ω] in
theorem prefix_power_le (a : ℕ) (hn : 2 ≤ N) (ha : 0 ≤ A) (hb : A ≤ 2*N) :
    A^a ≤ N^(2*(a:ℝ)+1) := by
  have he : A ≤ N^2 := by nlinarith only [hn,hb]
  have hN : 1 ≤ N := by linarith
  refine (pow_le_pow_left₀ ha he a).trans ?_
  rw [←pow_mul,←Real.rpow_natCast]
  exact Real.rpow_le_rpow_of_exponent_le hN (by push_cast; linarith)

end Board
end Gauge
end Critical.Shield.Method.Vary
end
