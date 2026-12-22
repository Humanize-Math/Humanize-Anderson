import PaperAlignment.PowerLensGlobal
import PaperAlignment.EarlierBriefCharge
import PaperAlignment.EarlierFocusedRange
import PaperAlignment.EarlierNear
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 1800000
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



set_option Elab.async false
variable {δ : ℝ} (hδ : 0 < δ)

def shortJumpEdge (hi : i ≤ endIndex) (X : TangentV) (z : ℕ → Ω) (p : PT) :=
  Reading.shortJump (d.point e) hδ z (d.jumpOperator y hi X z) p

theorem short_point_entries (X : TangentV) :
    ∀ᵐ z ∂ν₀, ∀ (i k : ℕ) (hi : i ≤ k) (hk : k ≤ endIndex) (p : PT),
      Reading.shortReport (d.point e).positive hδ (d.pointRow e hk X z) p =
        Reading.shortReport (d.point e).positive hδ (d.pointRow e (hi.trans hk) X z) p +
          ∑ j ∈ Finset.Ico i k, Reading.shortReport (d.point e).positive hδ (d.pointMotion e j X z) p := by
  filter_upwards [ae_all_iff.mpr fun j => ae_all_iff.mpr fun hj => d.point_step (j:=j) e hj X]
    with z hz i k hi hk p
  let F (l : ℕ) := if hl : l ≤ endIndex then
    Reading.shortReport (d.point e).positive hδ (d.pointRow e hl X z) p else 0
  have hh : F k - F i = ∑ j ∈ Finset.Ico i k,
      Reading.shortReport (d.point e).positive hδ (d.pointMotion e j X z) p := by
    rw [← Finset.sum_Ico_sub F hi]
    refine Finset.sum_congr rfl fun j hj => ?_
    have h := (Finset.mem_Ico.mp hj).2.trans_le hk
    simp only [F,dif_pos h.le,dif_pos (Nat.succ_le_of_lt h)]
    rw [←hz j h]
    simp only [Reading.shortReport,physicalHeatSmoothedKernel,ContinuousLinearMap.sub_apply,
      inner_sub_right,mul_sub]
  simp only [F,dif_pos hk,dif_pos (hi.trans hk)] at hh
  exact sub_eq_iff_eq_add'.mp hh

theorem short_point_restart {X : TangentV} (hk : k < endIndex) (h : d.BriefChangesAt e hδ hk X) :
    ∀ᵐ z ∂ν₀, z ∈ d.good → z ∈ (h₀).safe (s.grid.firstFace y) →
    ∀ (i : ℕ) (hi : i ≤ k) (l : ℕ) (hil : i ≤ l) (hl : l ≤ endIndex) (p : PT),
      Reading.shortReport (d.point e).positive hδ (d.pointRow e hl X z) p =
        d.shortPointOld e hδ (hi.trans hk.le) X z p -
          Reading.shortJump (d.point e) hδ z
            (-(scaling w A (r₀) X) • d.changeSum y (hi.trans hk.le) X z) p +
        ∑ j ∈ Finset.Ico i l, Reading.shortReport (d.point e).positive hδ (d.pointMotion e j X z) p := by
  unfold BriefChangesAt at h
  filter_upwards [d.short_point_entries e hδ X,h] with z hz hf hg hs i hi l hil hl p
  rw [hz i l hil hl p,d.short_point_report,hf hg hs i hi p]

end Board
end Gauge
end Critical.Shield.Method.Vary
end

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 1800000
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
open Tangent.Match Even
local notation "Op" => UnitTorusOperator
local notation "PT" => UnitTorus × UnitTorus
variable {k p : ℕ} {t H c : ℝ} {X : TangentV}


open Shot Even.Pieces Room
local notation "rad" => Tangent.Radii.radius N A θ



open Alarm.OffBall



variable {i l : ℕ}

set_option Elab.async false
variable {δ : ℝ} (hδ : 0 < δ)

def shortAnnularEntry (e : s.Shot t) (i k : ℕ) (X : TangentV) (x : PT) (z : ℕ → Ω) :=
  ∑ j ∈ Finset.Ico i k, Reading.shortReport (d.point e).positive hδ (d.pointMotion e j X z) x

theorem shortAnnularEntry_eq (e : s.Shot t) (hi : i ≤ k) (hk : k ≤ endIndex)
    (X : TangentV) (x : PT) :
    d.shortAnnularEntry hδ e i k X x =ᵐ[ν₀] fun z =>
      d.shortRowEntry hδ hk X e.bound e.arc x z - d.shortRowEntry hδ (hi.trans hk) X e.bound e.arc x z := by
  filter_upwards [d.short_point_entries e hδ X] with z hz
  rw [shortRowEntry,shortRowEntry,d.runningRow_block,d.runningRow_block]
  change d.shortAnnularEntry hδ e i k X x z =
    Reading.shortReport (d.point e).positive hδ (d.pointRow e hk X z) x -
    Reading.shortReport (d.point e).positive hδ (d.pointRow e (hi.trans hk) X z) x
  rw [hz i k hi hk x,add_sub_cancel_left]
  rfl

theorem shortAnnularEntry_bound (e : s.Shot t) (hi : i ≤ k) (hk : k ≤ endIndex)
    (X : TangentV) (x : PT) {p : ℕ} (hp : p ≠ 0) {E : Set (ℕ → Ω)}
    {C : ℝ} {Y Z : (ℕ → Ω) → ℂ}
    (hv : Bound ((ν₀).restrict E) p (fun z => d.shortRowEntry hδ hk X e.bound e.arc x z - Y z) C)
    (hu : Bound ((ν₀).restrict E) p (fun z => d.shortRowEntry hδ (hi.trans hk) X e.bound e.arc x z - Z z) C) :
    Bound ((ν₀).restrict E) p (fun z => d.shortAnnularEntry hδ e i k X x z - (Y z-Z z)) (2*C) := by
  have hh := hv.sub hu hp
  rw [←two_mul] at hh
  have he : (fun z => d.shortRowEntry hδ hk X e.bound e.arc x z - Y z -
        (d.shortRowEntry hδ (hi.trans hk) X e.bound e.arc x z - Z z)) =ᵐ[(ν₀).restrict E]
      (fun z => d.shortAnnularEntry hδ e i k X x z - (Y z-Z z)) := by
    filter_upwards [ae_restrict_of_ae (d.shortAnnularEntry_eq hδ e hi hk X x)] with z hz
    rw [hz]
    abel
  exact ⟨hh.pos,hh.measured.congr he,(eLpNorm_congr_ae he.symm).trans_le hh.upper⟩

end Board
end Gauge
end Critical.Shield.Method.Vary
end

