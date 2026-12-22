import Critical.TransitArcGreenCompact
import Critical.TransitArcGreenInterpolate
import Critical.TransitArcGreenDouble
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance transitArcGreenStabilityFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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

def TestedColumns (hj : j ≤ endIndex) (D c : ℝ) : Prop :=
  ∃ E : Set (ℕ → Ω), MeasurableSet E ∧
    (ν₀).real E + (ν₀).real E ≤ Real.exp (-(256*(c+2))*A)/8 ∧
    ∀ z ∉ E, ColumnTest (d.site hj) z s.startTime (rad j) D

omit [Nonempty Ω] in
theorem pressure_from_columns (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (m : Method q.setup) (B : ℝ)
    (g : Green.Scheme β heatCost) (hD : 0 ≤ D₁) :
    ∀ᶠ N in atTop, ∀ {A θ M : ℝ} {w : Input} {s : Gauge W φ m B A} (d : Board s w N θ M),
      A ≤ -w.1 → ∀ {j : ℕ} (hj : j < Tangent.Radii.count N A θ),
        Tangent.Radii.radius N A θ j ≤ Tangent.Radii.radius N A θ (j+1) →
        (Tangent.Radii.radius N A θ (j+1))^2/(Tangent.Radii.radius N A θ j)^2 ≤ N^(1/10000:ℝ) →
        ∀ {ρ c : ℝ}, ρ + s.buffer ≤ Tangent.Radii.radius N A θ j/A^12 →
        s.startTime ≤ (Tangent.Radii.radius N A θ j/A^10)^2 →
        d.TestedColumns hj.le D₁ c → d.PressureStability hj g.κ ρ c 24 := by
  obtain ⟨J₀,hJ,hf⟩ := Green.distant_pair q.beta (by unfold heatCost; positivity : 0 ≤ heatCost)
  have hK := add_nonneg (localFee_nn D₁) hJ
  filter_upwards [g.shift_price hK,eventually_ge_atTop (800:ℝ),eventually_ge_atTop layouts.choose,
    eventually_ge_atTop (8*m.dependency),eventually_ge_atTop (8*m.d.φ.radius)]
    with N hn hn' hL hd hφ A θ M w s d hw j hj hl hu ρ c hr hτ hcol
  have ha : 16 ≤ A := by linarith only [hn',d.fit.low]
  have hπ : 2*Real.pi < A := by linarith only [ha,Real.pi_le_four]
  have h₁ := (d.green_slender hn' hj.le).1
  have h₂ := (d.green_slender hn' hj).1
  rw [d.screen_radius] at h₁ h₂
  apply d.pressure_of_kernel g hK hj hl h₂ (hn hu)
  intro x
  obtain ⟨E,hE,hp,he⟩ := hcol
  refine ⟨Prod.fst ⁻¹' E ∪ Prod.snd ⁻¹' E,?_,?_⟩
  · exact (Twin.both_exceptions (μ:=ν₀) (rawInfo W (Metric.closedBall x ρ)ᶜ).le hE).trans hp
  have hh := (d.room.self_of_nhds).compact_kernel (d.restart_level_open hj.le)
    (s.scheduled d.fit d.small hj.le).arc hw ha (hL.trans d.fit.low) hπ (hd.trans d.fit.low)
    (hφ.trans d.fit.low) (d.fit.pos hj.le) h₁ (d.site_time hj.le) hr hτ hD x
  have hd' := hf (d.site hj.le) (d.room.self_of_nhds).cube rfl
    (d.green_slender hn' hj.le) (d.green_prepared hj.le)
  filter_upwards [hh] with z hz h₀' h₁' h₂' p
  have hf' := hd' z.1 z.2 p
  dsimp only at hf'
  rw [d.screen_radius] at hf'
  exact Green.combine_fees d.fit.positive.le d.fit.low (d.fit.pos hj.le)
    (Arc.weight_pos (d.fit.pos hj.le) _ _) (localFee_nn _) hJ
    (hz h₁' h₂' (he _ (fun h => h₀' (Or.inl h))) (he _ (fun h => h₀' (Or.inr h))) p) hf'

end Board
end Gauge
end Critical.Shield.Method.Vary
