import Critical.TangentThermalSlotEvents
import Critical.SpatialTotalGiven
import Critical.TangentThermalSensorWidth
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance tangentThermalSlotPlateFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 1300000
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

open Cubic.Warm


open Tangent.Even
local notation "Op" => UnitTorusOperator

open Shot.Thermal
local notation "H₀" => UnitTorusL2
local notation "Z₀" => (ℕ → Ω)
variable {i l : ℕ} {c : ℝ} {μ : Measure (ℕ → Ω)} [IsFiniteMeasure μ]


local notation "endLevel" => s.grid.firstFace (-Critical.Budget.a*A)
local notation "D₀" => Directions (endLevel+1)
local notation "π₀" => coord (endLevel+1)
variable {k n r o : ℕ}
open Shot.Backheat Room

variable {t γ : ℝ} {D : ℕ}

open Alarm.OffBall

local instance thermalSlotPlateSpace : MeasurableSpace C(UnitTorus, ℝ) := borel _
local instance thermalSlotPlateBorel : BorelSpace C(UnitTorus, ℝ) := ⟨rfl⟩

def SensorLayout (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (m : Method q.setup) (B : ℝ) : Prop :=
  ∃ K : ℝ, Gauge.sensorWidth W φ m B K ≤ m.C ∧
    ∀ᶠ u in 𝓝[>] (0:ℝ), m.Localized u 1 K

theorem plate_prices (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (m : Method q.setup) (hB : 0 < B) (family : Alarm.Family m)
    (hH : crudePrice m + 2 ≤ H) (hc : Clipping W φ (128*H) B)
    (hT : TalentiSharpSobolev4) (hh : 103 < m.H) (hδ : q.δ ≤ β)
    (hβ : β ≤ 1/100000000) (hg : ∀ᶠ M in atTop, Nonempty (Gauge W φ m B M))
    (hs : DecisionJets W φ m B) (hp : SensorLayout W φ m B) :
    ∀ᶠ R in atTop, ∀ᶠ J in atTop, ∀ᶠ A in atTop,
    ∀ {N θ M : ℝ} {s : Gauge W φ m B A} {w : Input} (d : Board s w N θ M),
      w ∈ Plate β J A → Through (s.rolling (-w.1) w.2.1) P (-A/100) (2*R) →
        d.ArcPrices (2*historyExponent m+60) := by
  obtain ⟨K,hK,hloc⟩ := hp
  have he := clip_depth hH hc
  have hw := Room.heat_on_plate W φ m hB family he hT hh hδ hβ hg
  have hv' := Room.given_plate W φ q hB m.H zero_lt_one K (m:=m)
    rfl hK hloc family he hT hh hδ hβ hg
  have ht := tendsto_id.const_mul_atTop (by norm_num : (0:ℝ) < 2)
  filter_upwards [ht.eventually hw,ht.eventually hv'] with R hw hv
  filter_upwards [hw,hv] with J hw hv
  have hη : (0:ℝ) < 1/16000 := by norm_num
  filter_upwards [hw hη heat_const_nonneg,hv hη] with A hw hv
  intro N θ M s w d hP hThrough l hℓ t ht ht'
  have hc : ∀ y ≤ -A/100, Through (s.rolling (-w.1) w.2.1) P y (2*R) :=
    fun _ hy i hi t hu h => hThrough i hi t hu (h.trans hy)
  have he := ht.1.trans ht'
  obtain ⟨E,hE,he',hy⟩ := hw d.room hℓ ht hP ht' (hc _ ht')
  obtain ⟨F,hF,hf,_,hp⟩ := hv d.room hℓ hP he (fun g => (hs g hℓ).1) (hc _ he)
  refine d.active_event hℓ ht hs hE hF he' hf hy ?_
  exact (hp (coord (s.grid.firstFace (-Critical.Budget.a*A)+1)) (coord_le _)).mono
    fun _ hz h₁ h₂ => (hz h₁ h₂).2

end Board
end Gauge
end Critical.Shield.Method.Vary
