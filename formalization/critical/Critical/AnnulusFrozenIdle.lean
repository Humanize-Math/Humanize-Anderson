import Critical.AnnulusFrozenRegister
import Critical.AnnulusFrozenRelay

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance annulusFrozenIdleFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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




theorem inactive_force (hk : k ≤ endIndex) (hu : d.FrozenHigh X 256 0 c) (hl : l ≤ s.grid.k) :
    d.frozenForce hk X l =ᵐ[ν₀] 0 := by
  obtain ⟨Y,hY,hy⟩ := (hu.2.1 l hl).add (hu.2.2 hk l hl) (by decide)
  have he : Y =ᵐ[ν₀] 0 := (eLpNorm_eq_zero_iff (p:=((256:ℕ):ℝ≥0∞)) hY.measured (by simp)).mp
    (le_zero_iff.mp (by simpa using hY.upper))
  filter_upwards [he,hy] with z hz hz'
  change Y z = 0 at hz
  change ‖(σ₀) • (h₀).frozenJet (v₀) s.surface l z +
    (σ₀) • d.frozenMotion hk X l z‖ ≤ Y z at hz'
  rw [hz,←smul_add,norm_le_zero_iff] at hz'
  change -(σ₀) • ((h₀).frozenJet (v₀) s.surface l z + d.frozenMotion hk X l z) = 0
  rw [neg_smul,hz',neg_zero]

theorem inactive_jump (hj : j < endIndex) (hu : d.FrozenHigh X 256 0 c) (x : PT) :
    eLpNorm (d.frozenJump hj X x) 128 (d.frozenPointLaw (j+1)) = 0 := by
  have hh (i : ℕ) (hi : i ≤ endIndex) := d.inactive_force (k:=j+1) hj hu
    (s.scheduled d.fit d.small hi).bound
  have he : d.frozenJump hj X x =ᵐ[ν₀] 0 := by
    filter_upwards [hh (j+1) hj,hh j hj.le] with z hz hz'
    simp only [frozenJump,level,hz,hz',Pi.zero_apply,sub_zero,Reading.jump,
      ContinuousLinearMap.zero_apply,inner_zero_right,mul_zero]
  rw [eLpNorm_congr_ae (ae_mono (show d.frozenPointLaw (j+1) ≤ ν₀ from
    Measure.restrict_le_self) he),eLpNorm_zero]

end Board
end Gauge
end Critical.Shield.Method.Vary
