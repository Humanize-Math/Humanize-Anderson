import PaperAlignment.EarlierMotion
import PaperAlignment.EarlierMiddle

/-! Equations T:restartid and T:restartZ together for every entry, with either endpoint convention. -/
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



theorem point_entries (X : TangentV) :
    ∀ᵐ z ∂ν₀, ∀ (i k : ℕ) (hi : i ≤ k) (hk : k ≤ endIndex) (p : PT),
      Reading.report (d.point e).positive (d.pointRow e hk X z) p =
        Reading.report (d.point e).positive (d.pointRow e (hi.trans hk) X z) p +
          ∑ j ∈ Finset.Ico i k, Reading.report (d.point e).positive (d.pointMotion e j X z) p := by
  filter_upwards [ae_all_iff.mpr fun j => ae_all_iff.mpr fun hj => d.point_step (j:=j) e hj X]
    with z hz i k hi hk p
  let F (l : ℕ) := if hl : l ≤ endIndex then
    Reading.report (d.point e).positive (d.pointRow e hl X z) p else 0
  have hh : F k - F i = ∑ j ∈ Finset.Ico i k,
      Reading.report (d.point e).positive (d.pointMotion e j X z) p := by
    rw [← Finset.sum_Ico_sub F hi]
    refine Finset.sum_congr rfl fun j hj => ?_
    have h := (Finset.mem_Ico.mp hj).2.trans_le hk
    simp only [F,dif_pos h.le,dif_pos (Nat.succ_le_of_lt h)]
    rw [← Reading.report_sub,hz j h]
  simp only [F,dif_pos hk,dif_pos (hi.trans hk)] at hh
  exact sub_eq_iff_eq_add'.mp hh

theorem point_restart {X : TangentV} (hk : k < endIndex) (h : d.ChangesAt e hk X) :
    ∀ᵐ z ∂ν₀, z ∈ d.good → z ∈ (h₀).safe (s.grid.firstFace y) →
    ∀ (i : ℕ) (hi : i ≤ k) (l : ℕ) (hil : i ≤ l) (hl : l ≤ endIndex) (p : PT),
      Reading.report (d.point e).positive (d.pointRow e hl X z) p =
        d.pointOld e (hi.trans hk.le) X z p -
          Reading.jump (d.point e) z
            (-(scaling w A (r₀) X) • d.changeSum y (hi.trans hk.le) X z) p +
        ∑ j ∈ Finset.Ico i l, Reading.report (d.point e).positive (d.pointMotion e j X z) p := by
  unfold ChangesAt at h
  filter_upwards [d.point_entries e X,h] with z hz hf hg hs i hi l hil hl p
  rw [hz i l hil hl p,d.point_report,hf hg hs i hi p]

end Board
end Gauge
end Critical.Shield.Method.Vary