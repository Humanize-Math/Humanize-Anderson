import Critical.TangentSlotMeasured
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance slotPulseSilentFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 540000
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

local instance slotPulseSilentSpace : MeasurableSpace C(UnitTorus, ℝ) := borel _
local instance slotPulseSilentBorel : BorelSpace C(UnitTorus, ℝ) := ⟨rfl⟩
open scoped Classical

open Even.Pieces

open Shot
local notation "PT" => UnitTorus × UnitTorus
local notation "Dᵣ" => UnitTorusDomain
local notation "ℓ₀" => level s N θ k
local notation "σ₀" => scaling w A (r₀) X
local notation "v₀" => passing w A (r₀) X
local notation "t₀" => Real.sqrt (s.grid.t (ℓ₀+1))
local notation "window₀" => A^4*(t₀)
local notation "size₀" => A^3*(rad k)


open scoped ComplexConjugate

def pulseRadius (s : Gauge W φ m B A) (l : ℕ) (S : ℝ) :=
  5*(A^2*Real.sqrt S) + m.cost s.grid (⌊A⌋₊:ℝ) l

theorem shifted_support {D : ℕ} {S : ℝ} (hS : s.grid.t l ≤ S) (hk : k ≤ endIndex) (X : TangentV) (hi : i ≤ k)
    (hl : l ≤ s.grid.k) (hn : 1 ≤ (⌊A⌋₊:ℝ)) (p : Ends)
    (hg : d.ThermalRadii hk i l D (pulseRadius s l S)) :
    ∀ᵐ z ∂ν₀, (h₀).frozenGood l z → ∀ f g : Dᵣ,
      Screen.Supported f (testing (A^2*Real.sqrt S) p.1) →
      Screen.Supported g (testing (A^2*Real.sqrt S) p.2) →
      ⟪(f:H₀),(h₀).frozenNoise (π₀) l z (d.heatRemainder hk hi X D p.2 z) (g:H₀)⟫_ℂ = 0 := by
  have hr : Real.sqrt (s.grid.t l) ≤ A^2*Real.sqrt S :=
    (Real.sqrt_le_sqrt hS).trans (le_mul_of_one_le_left (Real.sqrt_nonneg _) (one_le_pow₀ (hn.trans (Nat.floor_le s.pos.le))))
  filter_upwards [d.spot_remainder hk X hi hg p.2, (h₀).muted_noise (π₀) hl hn,
    (h₀).telescope_noise (π₀) hl] with z hz ht ht'
  intro hs f g hf hh
  let u := d.heatRemainder hk hi X D p.2 z
  exact silent_cross hl hr (ht hs u p.2 _ hz) _ (fun j => (h₀).incidence (π₀) j z u)
    (ht' hs u l le_rfl) hf hh


end Board
end Gauge
end Critical.Shield.Method.Vary
