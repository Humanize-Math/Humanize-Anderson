import Critical.TransitArcGreenPressure
import Critical.TransitArcGreenShift
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance transitArcGreenKernelFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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

def KernelStability (hj : j < endIndex) (ρ c K : ℝ) (n : ℕ) : Prop :=
  ∀ y : UnitTorus, ∃ F : Set (pair),
    (insideRefresh W y ρ).real F ≤ Real.exp (-(256*(c+2))*A)/8 ∧
    ∀ᵐ z ∂insideRefresh W y ρ, z ∉ F →
      (h₀).Quiet (ind j) n y z.1 → (h₀).Quiet (ind j) n y z.2 → ∀ p : PT,
      ‖physicalHeatSmoothedKernel (Green.cold (d.site hj.le))
        ((d.site hj.le).field z.1 - (d.site hj.le).field z.2) p‖ ≤
        Arc.weight (rad j) p.1 p.2 * (K*N^(-1/2:ℝ)/(rad j)^6)

omit [Nonempty Ω] in
theorem pressure_of_kernel (g : Green.Scheme β heatCost) (hK : 0 ≤ K)
    (hj : j < endIndex) (hl : rad j ≤ rad (j+1)) (hu : rad (j+1) ≤ 1)
    (hc : g.price * ((rad (j+1))^2/(rad j)^2) * (K*N^(-1/2:ℝ)) ≤ N^(-1/3:ℝ)/2)
    (h : d.KernelStability hj ρ c K n) :
    d.PressureStability hj g.κ ρ c n := by
  intro y x
  obtain ⟨F,hF,h⟩ := h y
  refine ⟨F,hF,?_⟩
  filter_upwards [h] with z hz hf h₁ h₂
  have ht := d.site_time hj.le
  have hl' : (d.site hj.le).S ≤ (rad (j+1))^2 :=
    ht.le.trans (pow_le_pow_left₀ (d.fit.pos hj.le).le hl _)
  have hn := zero_lt_one.trans d.fit.positive
  have hp := g.perturb (d.site hj.le) (d.fit.pos hj.le) ht x (d.fit.pos hj) hu hl' z.1 z.2
    (by positivity : 0 ≤ K*N^(-1/2:ℝ)) (hz hf h₁ h₂)
  rw [ht] at hp
  exact hp.trans (add_le_add le_rfl hc)

end Board
end Gauge
end Critical.Shield.Method.Vary
