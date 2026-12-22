import Critical.AnnulusFrozenVectorJoint
import Critical.AnnulusFrozenRows
import Critical.TransitFrozenStrong
import Critical.TransitFrozenSensor

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance annulusFrozenVersionFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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




theorem recent_meas (hk : k ≤ endIndex) (i : ℕ)
    (hl : l < level s N θ k) (hp : RateProbes s K) :
    ∃ F : (ℕ → Ω) → UnitTorus → ℝ, Measurable (Function.uncurry F) ∧
      (∀ z x, 0 ≤ F z x) ∧ (∀ z, ∃ b : ℝ, ∀ x, F z x ≤ b) ∧
      ∀ᵐ z ∂μ₀, F z = d.frozenRecent hk X i l z := by
  let hi := (pause_le s N θ k i).trans hk
  let U z := d.frozenMotion hk X l z - d.frozenMotion hi X l z
  have hj := hl.trans_le (s.scheduled d.fit d.small hk).bound
  have hm : AEStronglyMeasurable U (μ₀) :=
    (((d.motion hk X).frozen_strong hj.le).sub
      ((d.motion hi X).frozen_strong hj.le)).mono_measure
      (Measure.restrict_mono ((h₀).frozen_later hl.le) le_rfl)
  let V := hm.mk U
  have hs : 0 ≤ (σ₀) := (Shot.factor_pos A (r₀) w.2.1.2.1 X).le
  refine ⟨fun z x => (σ₀)*‖(h₀).frozenVectorRate l z 0 (V z) x‖,
    measurable_const.mul ((h₀).frozen_vector_joint hj 0 hm.stronglyMeasurable_mk).norm,
    fun z x => mul_nonneg hs (norm_nonneg _), ?_, ?_⟩
  · intro z
    refine ⟨(σ₀)*(sensorCost q K * (t₀) * ‖V z‖),fun x => mul_le_mul_of_nonneg_left ?_ hs⟩
    exact (h₀).frozen_kinetic_sensor hj z hp
      (by simp [Trajectory.Body.kinetic]) le_rfl x
  · filter_upwards [hm.ae_eq_mk] with z hz
    change U z = V z at hz
    rw [← hz]
    rfl

end Board
end Gauge
end Critical.Shield.Method.Vary
