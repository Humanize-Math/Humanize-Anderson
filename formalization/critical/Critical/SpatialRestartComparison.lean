import Critical.SpatialRestartJoint

import Critical.SpatialRestartPrior
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance spatialRestartComparisonFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 370000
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


variable {k : ℕ}


local notation "endLevel" => s.grid.firstFace (-Critical.Budget.a*A)



open Shot.Backheat Room

variable {i l n f o : ℕ} {η b ε D κ c : ℝ}
local notation "σ₀" => scaling w A (r₀) X
local notation "v₀" => passing w A (r₀) X
local notation "t₀" => s.grid.t (l+1)
local notation "window" => f+2+2*(4*n)
local notation "raise" => ((window)+2)*(6*n+7)
local notation "E₀" => Real.exp (c*A)*H

open Even
variable {E : Set (ℕ → Ω)} {a v : ℕ} {u γ : ℝ}
local notation "μ₀" => Measure.restrict (ν₀) (Room.frozenSafe (h₀) (level s N θ k))
local notation "entryOrder" => Board.order (window) (raise)




local instance spatialRestartComparisonSpace : MeasurableSpace C(UnitTorus, ℝ) := borel _
local instance spatialRestartComparisonBorel : BorelSpace C(UnitTorus, ℝ) := ⟨rfl⟩

open Even.Pieces
variable {ρ a₁ a₂ r₁ : ℝ}





variable {lo D : ℕ}
local notation "R₀" => sensorRadius s l
local notation "loss" => Real.exp (-H*A)

local notation "ε₀" => Real.exp (-16*A)
local notation "sample" => (ℕ → Ω)
variable {b₁ b₂ : ℝ}

/-- At a common restart level for the two samples, the expression on
the actual sample is dominated by the cost on the refreshed sample plus
a perturbation. Only the two majorants need joint measurability. -/
structure CoupledCell (hk : k ≤ endIndex) (X : TangentV) (lo : ℕ) (x : UnitTorus)
    (ρ b₁ b₂ e : ℝ) where
  Y : (sample) → (PT) → ℝ
  Z : (sample) × (sample) → (PT) → ℝ
  small : Shot.JointEstimate ν₀ 128 Y b₁
  large : Shot.JointEstimate ν₀ 256 Y b₂
  error : Shot.JointEstimate (twins W (Metric.closedBall x ρ)) 128 Z e
  comparison : ∀ᵐ z ∂twins W (Metric.closedBall x ρ), ∃ i, lo ≤ i ∧ ∃ hi : i ≤ k,
    ∀ᵐ p ∂volume.restrict (Shot.cube (rad k) (M*Real.log N) x),
      ‖d.oldPulse hk hi X z.1 p - d.oldDifference hk hi X z.1 p‖ ≤
        scaling w A (r₀) X * (‖Y z.2 p‖ + ‖Z z p‖)

set_option Elab.async false in
/-- The localization cost does not depend on the number of potential
restart levels. In particular no measurable choice of the gap is needed. -/
theorem coupled_witness {hk : k ≤ endIndex} {x : UnitTorus} {lo : ℕ} (h : d.CoupledCell hk X lo x ρ b₁ b₂ ε)
    (h₁ : (2*(|M*Real.log N|+1))^4*b₁ ≤ a₁/2)
    (h₂ : (2*(|M*Real.log N|+1))^4*b₂ ≤ a₂/2)
    (he : (2*(|M*Real.log N|+1))^4*ε ≤ (ε₀)/2) :
    d.OldWitness hk X lo x ρ a₁ a₂ := by
  let F (z : ℕ → Ω) (T : ℝ) := ∃ i, lo ≤ i ∧ ∃ hi : i ≤ k,
    ‖d.oldIntegral hk hi X x z‖ / scaling w A (r₀) X ≤ T
  have hr := d.fit.pos hk
  let ℓ := M*Real.log N
  refine local_choice (W:=W) (x:=x) (ρ:=ρ) (F:=F)
    ((h.small.total (by decide) hr ℓ x).mono h₁)
    ((h.large.total (by decide) hr ℓ x).mono h₂)
    ((h.error.total (by decide) hr ℓ x).mono he) (Real.exp_pos _).le ?_ ?_
  · rintro z t v ht ⟨i,hi,hk,hu⟩
    exact ⟨i,hi,hk,hu.trans ht⟩
  have hu : MeasurePreserving Prod.snd (twins W (Metric.closedBall x ρ)) ν₀ :=
    Twin.second _ _
  filter_upwards [h.comparison,hu.quasiMeasurePreserving.ae (h.small.entries (by decide)),
    h.error.entries (by decide)] with z hz hy hz'
  obtain ⟨i,hlo,hi,hp⟩ := hz
  refine ⟨i,hlo,hi,?_⟩
  exact Shot.cube_bound (X:=fun p => d.oldPulse hk hi X z.1 p - d.oldDifference hk hi X z.1 p)
    (Y:=h.Y) (Z:=h.Z) (ℓ:=ℓ) (x:=x) (y:=z.2) (z:=z)
    hr (Shot.factor_pos A (r₀) w.2.1.2.1 X) hy hz'
    hp


end Board
end Gauge
end Critical.Shield.Method.Vary
