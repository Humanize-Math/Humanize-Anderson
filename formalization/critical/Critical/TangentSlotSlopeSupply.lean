import Critical.TangentSlotSlopePrice
import Critical.TangentSlotSlopeHeat
import Critical.TangentSlotSlopePlate
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance slotSlopeSupplyFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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

local instance slotSlopeSupplySpace : MeasurableSpace C(UnitTorus, ℝ) := borel _
local instance slotSlopeSupplyBorel : BorelSpace C(UnitTorus, ℝ) := ⟨rfl⟩

open Spatial

variable {η : ℝ}

/-- The subexponential fourth-moment estimate gives every earlier response
needed in the quiet comparison. The exceptional set can depend on the pair
of observation points and on the earlier index. -/
theorem power_mid (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (m : Method q.setup) (hB : 0 < B) (family : Alarm.Family m)
    (K : ℝ) (hc : Clipping W φ (64*(plateDepth (frozenExponent q m.H K)).val) B)
    (hsoft : Room.SoftChain (plateDepth (frozenExponent q m.H K)) W φ m B)
    (hT : TalentiSharpSobolev4) (hh : 103 < m.H) (hδ : q.δ ≤ β)
    (hβ : β ≤ 1/100000000) (hg : ∀ᶠ M in atTop, Nonempty (Gauge W φ m B M))
    (hs : DecisionJets W φ m B) (hK : Gauge.sensorWidth W φ m B K ≤ m.C)
    (hloc : ∀ᶠ u in 𝓝[>] (0:ℝ), m.Localized u 1 K) :
    ∀ᶠ R in atTop, ∀ᶠ J in atTop, ∀ {θ : ℝ}, 0 < θ → θ ≤ 1/100000000 → ∀ᶠ A in atTop,
    ∀ {N M : ℝ} {s : Gauge W φ m B A} {w : Input} (d : Board s w N θ M),
      w ∈ Plate β J A → Through (s.rolling (-w.1) w.2.1) P (-A/100) (2*R) →
        ∀ i : ℕ, d.PulseSlope i (frozenExponent q m.H K) := by
  have he := hc
  have hw := Room.soft_heat_on_plate W φ m hB family hsoft hT hh hδ hβ hg
  have hv' := Room.soft_plate W φ q hB m.H zero_lt_one K (m:=m)
    rfl hK hloc family he hsoft hT hh hδ hβ hg
  have ht := tendsto_id.const_mul_atTop (by norm_num : (0:ℝ) < 2)
  filter_upwards [ht.eventually hw,ht.eventually hv'] with R hw hv
  filter_upwards [hw,hv] with J hw hv
  intro θ hθ hθ'
  have hη : 0 < θ/8 := by positivity
  filter_upwards [hw hη pulse_const_nonneg,hv hη (by linarith only [hθ']),
    power_line_price q hθ] with A hw hv hcost
  intro N M s w d hP hThrough i
  refine d.power_line (c:=frozenExponent q m.H K) ?_ hcost
  intro l hℓ t ht ht'
  have hc : ∀ y ≤ -A/100, Through (s.rolling (-w.1) w.2.1) P y (2*R) :=
    fun _ hy i hi t hu h => hThrough i hi t hu (h.trans hy)
  have he := ht.1.trans ht'
  obtain ⟨E,hE,he',hy⟩ := hw d.room hℓ ht hP ht' (hc _ ht')
  obtain ⟨F,hF,hf,hp⟩ := hv d.room hℓ hP he (fun g => (hs g hℓ).1) (hc _ he)
  refine d.pulse_event (c:=frozenExponent q m.H K) (by linarith only [slot_exponent m K]) hℓ ht hs hE hF he' hf ?_ ?_
  · rwa [div_mul_cancel₀ _ s.pos.ne']
  rw [div_mul_cancel₀ _ s.pos.ne']
  exact hp (coord (s.grid.firstFace (-Critical.Budget.a*A)+1)) (coord_le _)

end Board
end Gauge
end Critical.Shield.Method.Vary
