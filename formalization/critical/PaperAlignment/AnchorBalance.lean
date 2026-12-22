import PaperAlignment.AnchorBoard
import PaperAlignment.AnchorChange

/-! A common linear velocity is used for every reading. -/
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance anchBalanceFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 500000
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
open Tangent.Anchored Shot
local notation "Op" => UnitTorusOperator
variable {k : ℕ}
set_option Elab.async false

local notation "endLevel" => s.grid.firstFace (-Critical.Budget.a*A)
attribute [local instance] Room.dual

def plainVariation (hj : j ≤ endIndex) (X : TangentV) (z : ℕ → Ω) :=
  let p := s.scheduled d.fit d.small hj
  (((d.site hj).base^2:ℝ):ℂ) • p.forwardMap (h₀) (r₀) z X

theorem plainVariation_sub (hj : j ≤ endIndex) (hk : k ≤ endIndex) (X : TangentV) (z : ℕ → Ω) :
    let a := d.site hj
    let V := (d.motion hk X).response (level s N θ j)
    let c := Shot.factor A (r₀) w.2.1.2.1 X
    d.plainVariation hj X z - d.invVariation hj hk X z =
      c • MotionData.sandwich (a.G z) (V z) := by
  intro a V c
  let e := s.scheduled d.fit d.small hj
  let F := e.forwardMap (h₀) (r₀) z X
  have he : d.invVariation hj hk X z =
      (((a.base^2:ℝ):ℂ) • F) + c • (a.G z * (V z * a.G z)) := by
    change (((a.base^2:ℝ):ℂ) • (F + (((a.base^2)⁻¹:ℝ):ℂ) • (a.G z * ((c • V z) * a.G z)))) = _
    rw [smul_add,smul_smul,←Complex.ofReal_mul,mul_inv_cancel₀ (sq_pos_of_pos a.base_pos).ne',
      Complex.ofReal_one,one_smul,smul_mul_assoc,mul_smul_comm]
  rw [he]
  change ((a.base^2:ℝ):ℂ) • F - _ = c • -(a.G z * V z * a.G z)
  rw [mul_assoc,smul_neg]
  abel

theorem anchor_balanced (hj : j ≤ endIndex) (hk : k ≤ endIndex) (X : TangentV)
    (hb : d.RowBudget) :
    balanced (d.site hj) ν₀ (d.plainVariation hj X) (d.invVariation hj hk X) := by
  let a := d.site hj
  let U := (d.motion hk X).response (level s N θ j)
  let c := Shot.factor A (r₀) w.2.1.2.1 X
  let p := s.scheduled d.fit d.small hj
  have he : level s N θ j ≤ endLevel := s.grid.first_le ((d.radius_upper hj).trans (by
    rw [show -A/100 = -Critical.Budget.a*A by unfold Critical.Budget.a; ring]
    exact (s.endShot d.fit d.small).arc.2))
  obtain ⟨e⟩ := (d.motion hk X).swirls (d.fit.positive.le.trans d.fit.low)
  have hr : p.Transport (h₀) U := ((e.earlier he).transports p hb).1
  obtain ⟨u,hu⟩ := hr

  intro L b Q J
  let F z := L (MotionData.sandwich (a.G z) (U z))
  let G z := (L (a.G z) + b) * F z
  have hz : (Integrable F ν₀ ∧ ∫ z, F z ∂ν₀ = 0) ∧ (Integrable G ν₀ ∧ ∫ z, G z ∂ν₀ = 0) :=
    Anchored.conserved (Lens.Annular.model a).upper hu L b
  have hq : Q = fun z => c • F z := by
    funext z
    unfold Q
    rw [d.plainVariation_sub,map_smul]
  have hg : J = fun z => c • G z := by
    funext z
    unfold J
    rw [hq]
    exact mul_smul_comm _ _ _
  rw [hg,hq]
  refine ⟨⟨hz.1.1.smul c,?_⟩,hz.2.1.smul c,?_⟩
  · rw [integral_smul,hz.1.2,smul_zero]
  · rw [integral_smul,hz.2.2,smul_zero]

end Board
end Gauge
end Critical.Shield.Method.Vary
end
