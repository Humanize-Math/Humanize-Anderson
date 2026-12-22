import Critical.TransitArcGreenStability
import Critical.TransitArcGreenPhysical
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance transitArcGreenPressurePathFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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


open Even.Pieces
variable {n D : ℕ}

open Shot.Backheat Room Alarm.OffBall.Source
local notation "pair" => ((ℕ → Ω) × (ℕ → Ω))
local notation "site₀" => d.site (j:=j)


variable {D₁ : ℝ}
open Critical.Collar.Profile (layouts)


theorem physical_stability (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (m : Method q.setup) (hb : 0 < B) (hf : Family m)
    {ζ₀ : Spatial.Deep.Depth} (hc : Clipping W φ (64*ζ₀.val) B)
    (hT : TalentiSharpSobolev4) (hh : 103 < m.H) (hδ : q.δ ≤ β)
    (hu : β ≤ 1/100000000) (hg : ∀ᶠ M in atTop, Nonempty (Gauge W φ m B M))
    (g : Green.Scheme β heatCost) :
    ∀ᶠ R in atTop, ∀ᶠ J in atTop, ∀ᶠ N in atTop,
      ∀ {A θ M : ℝ} {w : Input} {s : Gauge W φ m B A} (d : Board s w N θ M),
      w ∈ Plate β J A → ⌊-w.1⌋₊ = ⌊A⌋₊ →
      Through (s.rolling (-w.1) w.2.1) P (-A/100) (2*R) →
      ∀ {j : ℕ} (hj : j < Tangent.Radii.count N A θ),
        Tangent.Radii.radius N A θ j ≤ Tangent.Radii.radius N A θ (j+1) →
        (Tangent.Radii.radius N A θ (j+1))^2/(Tangent.Radii.radius N A θ j)^2 ≤ N^(1/10000:ℝ) →
        ∀ {ρ c : ℝ}, 256*(c+2)+1 ≤ 8*ζ₀.val →
        ρ + s.buffer ≤ Tangent.Radii.radius N A θ j/A^12 →
        s.startTime ≤ (Tangent.Radii.radius N A θ j/A^10)^2 →
        d.PressureStability hj g.κ ρ c 24 := by
  have ht := tendsto_id.const_mul_atTop (by norm_num : (0:ℝ) < 2)
  filter_upwards [ht.eventually (physical_columns W φ m hb hf hc hT hh hδ hu)] with R hR
  filter_upwards [ht.eventually hR] with J hJ
  obtain ⟨D,hD,hcol⟩ := hJ
  obtain ⟨A₀,hA⟩ := eventually_atTop.mp (hcol.and hg)
  filter_upwards [pressure_from_columns W φ m B g hD,eventually_ge_atTop A₀,
    eventually_ge_atTop (16:ℝ)] with N hp hn hn'
  intro A θ M w s d hw he hv j hj hl ht' ρ c hζ hr hτ
  apply hp d hw.1 hj hl ht' hr hτ
  have ha := hn.trans d.fit.low
  obtain ⟨v⟩ := (hA _ (ha.trans hw.1)).2
  have ht₀ := d.radius_upper hj.le
  have ht₁ : Real.log (Tangent.Radii.radius N A θ j) < -β*(-w.1) := by
    have hm := hw.2.1.trans (add_le_add (Nat.floor_le s.pos.le) le_rfl)
    linarith only [ht₀,mul_le_mul_of_nonneg_left hm q.beta.le,
      mul_le_mul_of_nonneg_right hu s.pos.le,hu,hn',d.fit.low]
  have hv' : Through (s.rolling (-w.1) w.2.1) P (Real.log (Tangent.Radii.radius N A θ j)) (2*R) :=
    fun i hi t h ht => hv i hi t h (ht.trans ht₀)
  obtain ⟨E,hE,hp',h₀'⟩ := (hA A ha).1 d.room.self_of_nhds v (d.restart_level_open hj.le).le
    (s.scheduled d.fit d.small hj.le).arc hw.1 he ht₁ hw.2.2 hv'
  refine ⟨E,hE,(add_le_add hp' hp').trans
    (Twin.doubled_tail (hn'.trans d.fit.low) (Spatial.Deep.depth_pos ζ₀).le hζ hw.1),?_⟩
  rw [Real.exp_log (d.fit.pos hj.le)] at h₀'
  exact h₀'

end Board
end Gauge
end Critical.Shield.Method.Vary
