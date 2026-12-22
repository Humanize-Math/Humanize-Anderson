import Critical.TransitArcGreenStable
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance transitArcGreenPressureFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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


open Even.Pieces Shot.Backheat Room
variable {n D : ℕ}
theorem green_local_pressure (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (m : Method q.setup) (B : ℝ)
    (g : Green.Scheme β heatCost) (hC : 0 ≤ C) (hχ : 0 < χ) (D n : ℕ) :
    ∀ᶠ N in atTop, Room.PlateEntries W φ m B J R C N →
      ∀ {A θ M : ℝ} {w : Input} {s : Gauge W φ m B A} (d : Board s w N θ M),
      w ∈ Plate β J A → Through (s.rolling (-w.1) w.2.1) P (-A/100) (2*R) →
      ∀ {j : ℕ} (hj : j < Tangent.Radii.count N A θ),
        Tangent.Radii.radius N A θ j ≤ Tangent.Radii.radius N A θ (j+1) →
        (Tangent.Radii.radius N A θ (j+1))^2/(Tangent.Radii.radius N A θ j)^2 ≤ N^(1/10000:ℝ) →
        ∀ {ρ u c : ℝ}, d.DecisionSignals →
        d.room.self_of_nhds.FrozenCells (level s N θ j) χ u → 256*(c+2)+1 ≤ u →
        (∀ l < level s N θ j, s.grid.t (level s N θ j) ≤ A^n*s.grid.t (l+1) →
          max s.buffer ρ ≤ χ*Real.sqrt (s.grid.t (l+1))) →
        d.PressureStability hj g.κ ρ c n → d.LocalPressure hj g.κ ρ c D := by
  obtain ⟨A₀,hA⟩ := eventually_atTop.1 (green_refresh_price q hχ D n)
  filter_upwards [green_half_survey (J:=J) (R:=R) W φ m B g hC,green_half_price D,
    eventually_ge_atTop A₀] with N h ht hn
  intro hc A θ M w s d hp hv j hj hl hu ρ u c hs hf hcu hr hd
  refine d.green_stable_test hj (fun x => (h hc d hp hv hj hl hu x).trans (ht d.fit)) ?_ hd
  intro y V hV
  have hk := (d.restart_level_open hj.le).le
  have ha := d.raw_from_frozen hs hk hf
  exact (d.room.self_of_nhds.conditional_quiet hk ha n y y hV hr).trans
    (hA A (hn.trans d.fit.low) ((Nat.cast_le.mpr hk).trans s.grid.count)
      hcu measureReal_nonneg)

end Board
end Gauge
end Critical.Shield.Method.Vary
