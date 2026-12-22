import PaperAlignment.EarlierPoint
import Critical.AnnulusFreeCurrent

/-! The exact successive annular velocities in the restart identity, at arbitrary observation radii. -/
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


/-- The j-th annular motion inserted at an earlier boundary, tested at the current observation. -/
def pointMotion (j : ℕ) (X : TangentV) (z : ℕ → Ω) : Op :=
  if hj : j < endIndex then ∫ t, ((rowArm (d.point e) z).comp
    (d.freeRowRate (s.grid.firstFace y) z)) (d.stepDirection hj X z t) else 0

theorem earlier_point_difference (hj : j < endIndex) (X : TangentV) (z : ℕ → Ω) :
    d.pointRow (i:=j+1) e hj X z - d.pointRow e hj.le X z =
      rowArm (d.point e) z
        (d.U (k:=j+1) hj X (s.grid.firstFace y) z - d.U hj.le X (s.grid.firstFace y) z) := by
  rw [d.point_eq,d.point_eq]
  let a := d.point e
  let v := (forward (r₀) w.2.1.2.1 X).2.1
  let V := (h₀).tangentJet (s.grid.firstFace y) z (forward (r₀) w.2.1.2.1 X)
  let T := d.U (k:=j+1) hj X (s.grid.firstFace y) z
  let U := d.U hj.le X (s.grid.firstFace y) z
  change Shot.sandwich a z v (V-T) - Shot.sandwich a z v (V-U) =
    (((a.base^2)⁻¹:ℝ):ℂ) • (a.G z * ((T-U)*a.G z))
  rw [Shot.sandwich,Shot.sandwich,← smul_sub,← mul_sub,add_sub_add_left_eq_sub,
    ← sub_mul,sub_sub_sub_cancel_left,Complex.ofReal_neg,neg_smul,← smul_neg,
    ← mul_neg,← neg_mul,neg_sub]

theorem point_step (hj : j < endIndex) (X : TangentV) :
    ∀ᵐ z ∂ν₀, d.pointRow (i:=j+1) e hj X z - d.pointRow e hj.le X z =
      d.pointMotion e j X z := by
  filter_upwards [d.increment hj X,d.direction_integrable hj X] with z hz hi
  rw [d.earlier_point_difference e hj X z,hz,pointMotion,dif_pos hj]
  rw [((rowArm (d.point e) z).comp (d.freeRowRate (s.grid.firstFace y) z)).integral_comp_comm hi]
  rfl

theorem point_motion (X : TangentV) :
    ∀ᵐ z ∂ν₀, ∀ (i k : ℕ) (hi : i ≤ k) (hk : k ≤ endIndex),
      d.pointRow e hk X z = d.pointRow e (hi.trans hk) X z +
        ∑ j ∈ Finset.Ico i k, d.pointMotion e j X z := by
  filter_upwards [ae_all_iff.mpr fun j => ae_all_iff.mpr fun hj => d.point_step (j:=j) e hj X]
    with z hz i k hi hk
  let F (l : ℕ) : Op := if hl : l ≤ endIndex then d.pointRow e hl X z else 0
  have hh : F k - F i = ∑ j ∈ Finset.Ico i k, d.pointMotion e j X z := by
    rw [← Finset.sum_Ico_sub F hi]
    refine Finset.sum_congr rfl fun j hj => ?_
    have h := (Finset.mem_Ico.mp hj).2.trans_le hk
    simp only [F,dif_pos h.le,dif_pos (Nat.succ_le_of_lt h)]
    exact hz j h
  simp only [F,dif_pos hk,dif_pos (hi.trans hk)] at hh
  exact sub_eq_iff_eq_add'.mp hh

end Board
end Gauge
end Critical.Shield.Method.Vary