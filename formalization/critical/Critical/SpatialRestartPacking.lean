import Critical.SpatialRestartAligned
import Critical.AnnulusFrozenPriceStep
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance spatialRestartPackingFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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




local instance spatialRestartPackingSpace : MeasurableSpace C(UnitTorus, ℝ) := borel _
local instance spatialRestartPackingBorel : BorelSpace C(UnitTorus, ℝ) := ⟨rfl⟩

open Even.Pieces
variable {ρ a₁ a₂ r₁ : ℝ}





variable {lo D : ℕ}
local notation "R₀" => sensorRadius s l
local notation "loss" => Real.exp (-H*A)

local notation "zone" => Room.safe (h₀) (level s N θ k)
local notation "raw" => Real.exp ((historyExponent m+41)*A)
local notation "sample" => (ℕ → Ω)


/-- Only probes whose second endpoint is in the measuring window are
charged. The volume scale and the number of active probe centers are
kept separate. -/
theorem panel_rms {hk : k ≤ endIndex}
    (hp : d.Panel hk X) (h : d.Proximity hk X ρ ε) (hρ : 0 < ρ) (hr : ρ/4 ≤ 1)
    (hs : (ν₀).real (zone)ᶜ ≤ Real.exp (-256*c)) {R : ℝ} (hR : 0 ≤ R)
    (π : Measure (PT)) [IsFiniteMeasure π] (x : UnitTorus)
    (hπ : ∀ᵐ t ∂π, dist t.2 x ≤ R*(ρ/4)) :
    Allowance W ρ 128 (fun z => spatialRMS π (fun t => hp.read t z))
      ((2*R+5)^4 * (Real.sqrt (π.real univ)*((load₀).D k X / (σ₀))))
      ((2*R+5)^4 * (Real.sqrt (π.real univ)*(raw))) 0
      (Real.sqrt (π.real univ)*(ε+4*(raw)*Real.exp (-c))) := by
  obtain ⟨q'⟩ := Seed.cover (show 0 < ρ/4 by positivity)
  obtain ⟨u,e,he⟩ := d.panel_slots_on hp h q' hs
  obtain ⟨J,hJ,hj⟩ := cluster_count q' hρ hr x hR e
  have hh : ∀ᵐ t ∂π, u.key t ∈ J := hπ.mono fun t ht => by rw [he]; exact hj _ ht
  exact (u.rms J hh).mono
    (mul_le_mul_of_nonneg_right hJ (mul_nonneg (Real.sqrt_nonneg _) (hp.low (0,0)).pos))
    (mul_le_mul_of_nonneg_right hJ (mul_nonneg (Real.sqrt_nonneg _) (hp.high (0,0)).pos))
    le_rfl le_rfl

end Board
end Gauge
end Critical.Shield.Method.Vary
