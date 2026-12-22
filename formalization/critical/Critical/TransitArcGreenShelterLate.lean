import Critical.TransitArcGreenShelterMeasure
import Critical.TransitArcGreenShelterRadius
import Critical.TransitArcGreenShelter
import Critical.TransitArcGreenSmall
import Critical.TransitArcGreenLocalized
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance transitArcGreenShelterLateFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 475000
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


theorem shelter_late_measure (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (m : Method q.setup) (B : ℝ) (hχ : 0 < χ) (D : ℕ) :
    ∀ᶠ A in atTop, ∀ {N θ M : ℝ} {w : Input} {s : Gauge W φ m B A}
      (d : Board s w N θ M) {j : ℕ} (hj : j < Tangent.Radii.count N A θ)
      {u c : ℝ} {X : TangentV} {H : ℝ}, d.DecisionSignals →
      (Tangent.Radii.radius N A θ (j+1))^2/(Tangent.Radii.radius N A θ j)^2 ≤ N^(1/10000:ℝ) →
      d.room.self_of_nhds.FrozenCells (level s N θ (j+1)) χ u → 256*(c+2)+1 ≤ u →
      0 ≤ H → A^62*s.startTime ≤ (Tangent.Radii.radius N A θ j)^2 →
      d.LocalRows hj X (sensorRadius s (level s N θ j)) H c D →
      ∀ i ≤ j, Tangent.Radii.radius N A θ j ≤ A^17*Tangent.Radii.radius N A θ i →
      ∀ x : UnitTorus, ∀ μ ≤ d.pointLaw (j+1),
        let ρ := sensorRadius s (level s N θ j)
        let S := (d.room.self_of_nhds.safe (level s N θ (j+1))) \ d.shelter i (j+1) x
        (SensorBound (W:=W) (A:=A) ρ D c ((ν₀).restrict S) →
         SensorBound (W:=W) (A:=A) ρ D c μ) →
        ∀ p : PT, Capped μ 128 (d.sampleEntry (j:=j+1) hj X p) ((A^32)⁻¹*H) := by
  filter_upwards [green_refresh_price q hχ D 19,green_fee D,eventually_ge_atTop (1/χ),
    eventually_ge_atTop (bufferPrice m φ B)] with A hv hf ha hb
  intro N θ M w s d j hj u c X H hs ht hc hu hH hlate hrows i hi hr x μ hμ ρ S htransfer p
  have hk := (d.restart_level_open (k:=j+1) hj).le
  have he := d.raw_from_frozen hs hk hc
  obtain ⟨hl,hr'⟩ := d.shelter_radius hj hi ht hr ((div_le_iff₀' hχ).mp ha) hb hlate
  refine (hrows p).2.submeasure (κ:=greenRate D A) (A:=A) (H:=256*(c+2)) Measure.restrict_le_self
    hμ (htransfer ?_) ?_
  · intro y T hT
    have hm : MeasurableSet T := (rawInfo W _).le _ hT
    rw [Measure.real,Measure.restrict_apply hm,Set.inter_comm]
    change (ν₀).real (S ∩ T) ≤ _
    have hh := hv ((Nat.cast_le.mpr hk).trans s.grid.count) hu
      (show 0 ≤ (ν₀).real T from measureReal_nonneg)
    refine (d.shelter_conditional hj he x y hT hl hr').trans (hh.trans ?_)
    exact add_le_add (mul_le_mul_of_nonneg_right
      (div_le_self (Real.exp_pos _).le (by norm_num)) measureReal_nonneg)
      (div_le_self (Real.exp_pos _).le (by norm_num))
  refine (le_mul_of_one_le_left ?_ (by norm_num : (1:ℝ) ≤ 7^4)).trans (hf hH)
  have ha := s.pos
  unfold Even.fee
  positivity

end Board
end Gauge
end Critical.Shield.Method.Vary
