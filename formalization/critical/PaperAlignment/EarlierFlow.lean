import PaperAlignment.EarlierIndices
import Critical.OriginMaskGrowth
import Critical.AnnulusGridLater

/-! Propagation through the intermediate changes up to an arbitrary log radius. -/
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 920000
set_option synthInstance.maxHeartbeats 120000
set_option maxRecDepth 3000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {β N K B J : ℝ} {q : Plan β} {m : Method q.setup}
local notation "State" => Trajectory.Body
local notation "Input" => ℝ × State × State
open MeanPath
variable {L R A M : ℝ} {w : Input} {s : Gauge W φ m B A}
open Tangent
namespace Gauge
open VaryMatrix
open scoped ContinuousMap
open Tangent.Cylindrical Channel Tangent.Cylindrical.Local Tangent.Cylindrical.Local.Lattice
open scoped ScoreNoise
open Tangent.Radii
open Lifts (MatrixData)
namespace Board
variable {θ C : ℝ} {i j k l n f p : ℕ} (d : Board s w N θ M)
local notation "endIndex" => Tangent.Radii.count N A θ
local notation "r₀" => Tangent.Radii.radius N A θ 0
local notation "h₀" => d.room.self_of_nhds
local notation "TangentV" => Tangent.Match.Velocity MatrixData
local notation "rad" => Tangent.Radii.radius N A θ
local notation "ind" => level s N θ
open Shot.Backheat Room Shot.Thermal

variable [StandardBorelSpace Ω] [Nonempty Ω]
local notation "ν₀" => (Seed.product P : Measure (ℕ → Ω))
open Even Even.Pieces


open Tangent.Match
local notation "Op" => UnitTorusOperator
local notation "PT" => UnitTorus × UnitTorus
variable {y : ℝ} (e : s.Shot y)

include e in
theorem point_force_eq (hk : k ≤ endIndex) (X : TangentV) :
    ∀ᵐ z ∂((ν₀).restrict ((h₀).safe (s.grid.firstFace y))), d.pointForce y hk X z =
      -(scaling w A (r₀) X) • d.state hk X z (s.grid.firstFace y) := by
  let i := s.grid.firstFace y
  let v := passing w A (r₀) X
  let c := scaling w A (r₀) X
  have hc : c ≠ 0 := (Shot.factor_pos A (r₀) w.2.1.2.1 X).ne'
  have hv : (-c) • v = forward (r₀) w.2.1.2.1 X := by
    unfold v passing
    rw [smul_smul,neg_mul_neg,mul_inv_cancel₀ hc,one_smul]
  have hi : i ≤ s.grid.k := e.bound
  filter_upwards [(h₀).tangentJet_eq d.room hi v] with z hz
  change (h₀).tangentJet i z (forward (r₀) w.2.1.2.1 X) - c • (d.motion hk X).response i z =
    (-c) • ((h₀).jet v s.surface i z + (d.motion hk X).response i z)
  rw [←hv,map_smul,hz,smul_add,neg_smul,neg_smul,sub_eq_add_neg]

include e in
theorem point_follows (hi : i ≤ endIndex) (hr : Regime C N θ)
    {X : TangentV}
    (ho : Room.WindowResponse (h₀) (d.motion hi X).response (d.motion hi X).off) :
    ∀ᵐ z ∂((ν₀).restrict ((h₀).safe (s.grid.firstFace y))),
      (h₀).Follows z (passing w A (r₀) X) (d.state hi X z) (ind i) (s.grid.firstFace y) := by
  apply Shot.Propagates.along
  apply ho.carry e.bound
  intro l h
  rw [d.motion_off]
  intro j hj
  exact Nat.lt_succ.mpr ((d.level_le hi hj.le hr).trans
    (Finset.mem_Ico.mp h).1)

end Board
end Gauge
end Critical.Shield.Method.Vary