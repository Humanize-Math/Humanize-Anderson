import PaperAlignment.ShapeDriftStable
import PaperAlignment.ShapeDriftRows

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance instDriftLateLocal : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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



theorem shape_late_pressure (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ ψ : UnitTorusMollifier) (m : Method q.setup) (hb : 0 < B) (hf : Family m)
    {ζ₀ : Spatial.Deep.Depth} (hc : SegmentClipping W φ ψ (64*ζ₀.val) B)
    (hT : TalentiSharpSobolev4) (hh : 103 < m.H) (hδ : q.δ ≤ β)
    (hu : β ≤ 1/100000000) (hg : ∀ᶠ M in atTop, Nonempty (ShapeGauges W φ ψ m B M))
    (g : Green.Scheme β heatCost) :
    ∀ᶠ R in atTop, ∀ᶠ J in atTop, ∀ {χ C : ℝ}, 0 < χ → 0 ≤ C →
      ∀ D : ℕ, ∀ᶠ N in atTop, ∀ {tₛ : ℝ} (htₛ : tₛ ∈ Icc (0:ℝ) 1), Room.PlateEntries W (TwoLoop.Return.FinitePart.segment φ ψ tₛ htₛ) m B J R C N →
      ∀ {A θ M : ℝ} {w : Input} {s : Gauge W (TwoLoop.Return.FinitePart.segment φ ψ tₛ htₛ) m B A} (d : Board s w N θ M),
      w ∈ Plate β J A → ⌊-w.1⌋₊ = ⌊A⌋₊ →
      Through (s.rolling (-w.1) w.2.1) P (-A/100) (2*R) →
      ∀ {j : ℕ} (hj : j < Tangent.Radii.count N A θ),
        Tangent.Radii.radius N A θ j ≤ Tangent.Radii.radius N A θ (j+1) →
        (Tangent.Radii.radius N A θ (j+1))^2/(Tangent.Radii.radius N A θ j)^2 ≤ N^(1/10000:ℝ) →
        ∀ {ρ u c : ℝ}, d.DecisionSignals →
        d.room.self_of_nhds.FrozenCells (level s N θ j) χ u →
        256*(c+2)+1 ≤ u → 256*(c+2)+1 ≤ 8*ζ₀.val →
        ρ ≤ Tangent.Radii.radius N A θ j/A^13 →
        A^28*s.startTime ≤ (Tangent.Radii.radius N A θ j)^2 →
        d.LocalPressure hj g.κ ρ c D := by
  filter_upwards [shape_physical_stability W φ ψ m hb hf hc hT hh hδ hu hg g] with R hR
  filter_upwards [hR] with J hJ
  intro χ C hχ hC D
  filter_upwards [hJ,shape_green_local_pressure (R:=R) (J:=J) W m B g hC hχ D 24,
    eventually_ge_atTop (bufferPrice m (TwoLoop.Return.FinitePart.segment φ ψ 0 ⟨le_rfl,zero_le_one⟩) B),eventually_ge_atTop (2/χ)] with N hs ht hp hn
  intro tₛ htₛ hE A θ M w s d hw he hv j hj hl ht' ρ u c hsig hcell hu' hζ hr hτ
  have hk := d.restart_level_open hj.le
  obtain ⟨hb₀,hτ'⟩ := late_buffer s ((Nat.zero_le _).trans_lt hk) (hp.trans d.fit.low)
    (d.fit.pos hj.le) hτ
  have hχ' : 2 ≤ χ*A := (div_le_iff₀' hχ).mp (hn.trans d.fit.low)
  exact ht hE d hw hv hj hl ht' hsig hcell hu' (d.lens_window hj.le hχ' (max_le hb₀ hr))
    (hs htₛ d hw he hv hj hl ht' hζ (buffer_pair (by linarith only [s.large])
      (d.fit.pos hj.le) hr hb₀) hτ')


end Board
end Gauge
end Critical.Shield.Method.Vary
end
