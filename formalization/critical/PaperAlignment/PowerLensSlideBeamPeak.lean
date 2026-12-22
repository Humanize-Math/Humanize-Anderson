import PaperAlignment.PowerLensSlideBeamRaw

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance slideBeamPeakFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 3900000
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




open Even.Pieces
local notation "D₀" => Directions (endLevel+1)
local notation "ord" => Tangent.Radii.order N A θ j
local notation "lag" => lattice N A θ (j+1)
local notation "L₁" => annulus N θ
local notation "C₁" => FreeSum.Cell (ord)

local instance slideBeamPeakSpace : MeasurableSpace C(UnitTorus, ℝ) := borel _
local instance slideBeamPeakBorel : BorelSpace C(UnitTorus, ℝ) := ⟨rfl⟩
open scoped Classical
open FreeSum
variable {x : UnitTorus} (π : Coupling W (shiftNoise x))


open Metric
local notation "c₁" => 256*(1+|M|)
local notation "σ₁" => c₁*Real.log N/(ord:ℝ)

set_option Elab.async false
open Shot Even
variable {dP : ℝ}

open Room
variable [HeatRatio] {σ : ℝ} (hσ : 0 < σ)

/-- Full-law supremum of the physical derivative with both inverse legs. -/
def beamPeak (hj : j ≤ endIndex) (X : TangentV) : ℝ≥0∞ :=
  ⨆ p, eLpNorm (d.beamInput hj hj X p) 128 ν₀

def beamHeight (X : TangentV) (H : ℝ) :=
  H + (Finset.range (endIndex+1)).sup' (Finset.nonempty_range_iff.mpr (Nat.succ_ne_zero _))
    (fun i => (rad i / (r₀))^(1/4:ℝ) * (d.beamPeak (min_le_right i (endIndex)) X).toReal)

def beamMajor (X : TangentV) (H : ℝ) (i : ℕ) :=
  ((r₀) / rad i)^(1/4:ℝ) * d.beamHeight X H

theorem beam_finite (hh : d.ShortPointOrders hσ X 128 H) (hj : j ≤ endIndex) :
    d.beamPeak hj X ≠ ⊤ := by
  apply ne_of_lt
  refine lt_of_le_of_lt (b:=ENNReal.ofReal (ratioConst^2*H)) (iSup_le (fun p => ?_)) ENNReal.ofReal_lt_top
  have he := (d.beam_input_order hσ hh hj hj p).2 128 (by norm_num)
  simpa only [ENNReal.ofReal_ofNat] using he.2

theorem beam_charge (hj : j ≤ endIndex) (hf : d.beamPeak hj X ≠ ⊤) :
    d.charge hj X ≤ 4 * (d.beamPeak hj X).toReal := by
  let e := s.scheduled d.fit d.small hj
  let a := d.site hj
  let D := (d.beamPeak hj X).toReal
  have hu : ∀ p : PT, eLpNorm (d.beamInput hj hj X p) (ENNReal.ofReal 128) ν₀ ≤ ENNReal.ofReal D := by
    intro p
    unfold D
    rw [ENNReal.ofReal_toReal hf,ENNReal.ofReal_ofNat]
    exact le_iSup (fun p => eLpNorm (d.beamInput hj hj X p) 128 ν₀) p
  unfold charge
  apply ENNReal.toReal_le_of_le_ofReal (mul_nonneg (by norm_num) ENNReal.toReal_nonneg)
  unfold Shot.blockNorm
  refine iSup_le fun p => ?_
  have hi := a.report_of_inversePoint ((h₀).observation_time e.bound e.arc) (h₀).cube rfl
    (d.current_global_meas hj hj X) (show 0 ≤ D from ENNReal.toReal_nonneg) (by norm_num : (4:ℝ) ≤ 128) hu p
  rw [ENNReal.ofReal_ofNat] at hi
  exact (eLpNorm_mono_measure _ Measure.restrict_le_self).trans hi

theorem beam_major (hH : 0 ≤ H) (hk : k ≤ endIndex)
    (hf : ∀ {i} (hi : i ≤ endIndex), d.beamPeak hi X ≠ ⊤) :
    d.paperMajor X H k ≤ 4*d.beamMajor X H k := by
  have hr := d.fit.pos (Nat.zero_le _)
  have ht := d.fit.pos hk
  unfold paperMajor beamMajor
  rw [mul_left_comm 4]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  unfold paperHeight beamHeight
  rw [mul_add]
  refine add_le_add (by linarith only [hH]) (Finset.sup'_le _ _ (fun i hi => ?_))
  have hi' : i ≤ endIndex := Nat.le_of_lt_succ (Finset.mem_range.mp hi)
  have hu := d.fit.pos hi'
  refine le_trans (mul_le_mul_of_nonneg_left (d.beam_charge _ (hf (min_le_right i (endIndex)))) (by positivity)) ?_
  rw [mul_left_comm]
  exact mul_le_mul_of_nonneg_left (Finset.le_sup' (fun i => (rad i / (r₀))^(1/4:ℝ) *
    (d.beamPeak (min_le_right i (endIndex)) X).toReal) hi) (by norm_num)

theorem beam_height_floor (hk : k ≤ endIndex) (hH : 0 ≤ H) (hlog : 100 ≤ Real.log N) :
    Real.exp (-A)*H ≤ d.beamMajor X H k := by
  have hb := d.fit.pos (Nat.zero_le (endIndex))
  have ha := d.fit.pos hk
  have hr : rad k ≤ 1 := (Real.log_nonpos_iff ha.le).mp
    ((d.radius_upper hk).trans (by linarith only [s.pos]))
  have h₁ : H ≤ d.beamHeight X H := by
    unfold beamHeight
    refine le_add_of_nonneg_right ?_
    have hi := Finset.le_sup' (fun i => (rad i / (r₀))^(1/4:ℝ) *
      (d.beamPeak (min_le_right i (endIndex)) X).toReal) (Finset.mem_range.mpr
      (Nat.lt_succ_of_le hk))
    exact (by positivity : 0 ≤ (rad k / (r₀))^(1/4:ℝ) *
      (d.beamPeak (min_le_right k (endIndex)) X).toReal).trans hi
  refine mul_le_mul ?_ h₁ hH (by positivity)
  have he : Real.exp (-A) ≤ (r₀)/rad k :=
    (d.origin_radius_lower hlog).trans (le_div_self hb.le ha hr)
  refine le_trans ?_ (Real.rpow_le_rpow (Real.exp_pos _).le he (by norm_num : (0:ℝ) ≤ 1/4))
  rw [←Real.exp_mul,Real.exp_le_exp]
  linarith only [s.pos]

end Board
end Gauge
end Critical.Shield.Method.Vary
end
