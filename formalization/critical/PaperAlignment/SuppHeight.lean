import PaperAlignment.SuppEarlier
import Critical.AnnulusEvenField

/-! The finite maximum H° and its weighted values H_i in the manuscript.
The values D_i are computed by the actual, non-recursive block norms. -/
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance suppHeightFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 640000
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


open scoped ENNReal

def paperHeight (d : Board s w N θ M) (X : TangentV) (H : ℝ) :=
  H + (Finset.range (endIndex+1)).sup' (Finset.nonempty_range_iff.mpr (Nat.succ_ne_zero _))
    (fun i => (rad i / (r₀))^(1/4:ℝ) * d.charge (min_le_right i (endIndex)) X)

def paperMajor (d : Board s w N θ M) (X : TangentV) (H : ℝ) (i : ℕ) :=
  ((r₀) / rad i)^(1/4:ℝ) * d.paperHeight X H

theorem paperHeight_le (hk : k ≤ endIndex) (X : TangentV) (H : ℝ) :
    H + (rad k / (r₀))^(1/4:ℝ) * d.charge hk X ≤ d.paperHeight X H := by
  apply add_le_add le_rfl
  rw [←d.charge_min hk]
  exact Finset.le_sup' (fun i => (rad i / (r₀))^(1/4:ℝ) *
    d.charge (min_le_right i (endIndex)) X) (Finset.mem_range.mpr (Nat.lt_succ_of_le hk))

theorem charge_le_paperMajor (hk : k ≤ endIndex) (X : TangentV) (hh : 0 ≤ H) :
    d.charge hk X ≤ d.paperMajor X H k := by
  have ha := d.fit.pos hk
  have hb := d.fit.pos (Nat.zero_le (endIndex))
  refine le_trans ?_ (mul_le_mul_of_nonneg_left
    ((le_add_of_nonneg_left hh).trans (d.paperHeight_le hk X H)) (by positivity))
  rw [←mul_assoc,←Real.mul_rpow (by positivity) (by positivity),
    div_mul_div_cancel₀ ha.ne',div_self hb.ne',Real.one_rpow,one_mul]

include d in
theorem origin_radius_lower (hN : 100 ≤ Real.log N) :
    Real.exp (-A) ≤ (r₀) := by
  refine le_trans ?_ (d.fit.brackets (Nat.zero_le _)).1
  rw [d.fit.time_zero,Real.exp_add]
  have h := Real.add_one_le_exp (Real.log N/100)
  linarith only [mul_le_mul_of_nonneg_left
    (show 2 ≤ Real.exp (Real.log N/100) by linarith only [h,hN]) (Real.exp_pos (-A)).le]

theorem floor_le_paperMajor (hk : k ≤ endIndex) (X : TangentV) (hh : 0 ≤ H)
    (hN : 100 ≤ Real.log N) :
    Real.exp (-A)*H ≤ d.paperMajor X H k := by
  have ha := d.fit.pos hk
  have hb := d.fit.pos (Nat.zero_le (endIndex))
  have hr : rad k ≤ 1 := (Real.log_nonpos_iff ha.le).mp
    ((d.radius_upper hk).trans (by linarith only [s.pos]))
  have h₁ : H ≤ d.paperHeight X H :=
    (le_add_of_nonneg_right (mul_nonneg (Real.rpow_nonneg (by positivity) _)
       (d.charge_nn hk X))).trans (d.paperHeight_le hk X H)
  refine mul_le_mul ?_ h₁ hh (by positivity)
  have he : Real.exp (-A) ≤ (r₀)/rad k :=
    (d.origin_radius_lower hN).trans (le_div_self hb.le ha hr)
  refine le_trans ?_ (Real.rpow_le_rpow (Real.exp_pos _).le he (by norm_num : (0:ℝ) ≤ 1/4))
  rw [←Real.exp_mul,Real.exp_le_exp]
  linarith only [s.pos]

theorem entry_le_paperMajor (hk : k ≤ endIndex) (X : TangentV) (hh : 0 ≤ H)
    (hN : 100 ≤ Real.log N) (x : PT) :
    let a := s.scheduled d.fit d.small hk
    pastSize (d.pointLaw k) 128 A H (d.rowEntry hk X a.bound a.arc x) ≤ d.paperMajor X H k := by
  intro a
  refine max_le (d.floor_le_paperMajor hk X hh hN) (le_trans ?_ (d.charge_le_paperMajor hk X hh))
  have he := d.entry_128 hk X x
  rw [d.reading_charge k hk] at he
  rw [show d.rowEntry hk X a.bound a.arc x = d.sampleEntry hk X x from
    funext (d.rowEntry_block hk X a x)]
  exact ENNReal.toReal_le_of_le_ofReal he.pos he.upper

#print axioms entry_le_paperMajor
end Board
end Gauge
end Critical.Shield.Method.Vary
