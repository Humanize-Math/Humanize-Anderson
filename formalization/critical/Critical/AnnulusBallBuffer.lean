import Critical.AnnulusBallRestriction
import Critical.AnnulusEvenLocal

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance annularBallBufferFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 190000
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

def bufferFactor (m : Method q.setup) (φ : UnitTorusMollifier) :=
  max φ.radius (2*m.d.φ.radius)

omit [StandardBorelSpace Ω] [Nonempty Ω] in
theorem buffer_small (s : Gauge W φ m B A) (hj : 0 < s.grid.k) :
    s.buffer ≤ Real.exp (-A) * bufferFactor m φ := by
  have hh : s.grid.t 0 ≤ Real.exp (-2*A) := by
    rw [s.grid.start]
    simpa only [mul_one] using micro_top (by norm_num : (0:ℝ) ≤ 2+1)
      (s.start 0).hb le_rfl s.pos.le (record_length s.pos (0:State)).ge
  have hu : Real.sqrt (s.grid.t 1) ≤ Real.exp (-A)*2 := by
    rw [Real.sqrt_le_iff,mul_pow,←Real.exp_nat_mul]
    push_cast
    refine ⟨by positivity, (s.grid.step 0 hj).2.trans ?_⟩
    rw [show (2:ℝ)*(-A) = -2*A by ring,mul_comm (Real.exp _)]
    exact mul_le_mul (by linarith only [q.setup.step,q.setup.small]) hh
      (s.grid.pos _).le (by norm_num)
  rw [buffer,bufferFactor,mul_max_of_nonneg _ _ (Real.exp_pos _).le,←mul_assoc]
  exact max_le_max le_rfl (mul_le_mul_of_nonneg_right hu m.d.φ.radius_nonneg)

omit [StandardBorelSpace Ω] [Nonempty Ω] in
theorem buffer_inside (m : Method q.setup) (φ : UnitTorusMollifier) {κ : ℝ} (hκ : 0 < κ) :
    ∀ᶠ N in atTop, ∀ {A θ M : ℝ} {s : Gauge W φ m B A} {w : Input}
      (_d : Board s w N θ M) {j l : ℕ}, j < Tangent.Radii.count N A θ →
        l ∈ between s N θ j → s.buffer ≤ κ*Real.sqrt (s.grid.t (l+1)) := by
  have hm := Real.tendsto_exp_atTop.comp
    (Real.tendsto_log_atTop.atTop_div_const (by norm_num : (0:ℝ)<100))
  filter_upwards [hm.eventually (eventually_ge_atTop (2*bufferFactor m φ/κ))]
    with N he A θ M s w d j l hj hl
  have hx : 2*bufferFactor m φ ≤ Real.exp (Real.log N/100)*κ := (div_le_iff₀ hκ).mp he
  have hu := (s.scheduled d.fit d.small hj.le).arc.2.trans
    (s.grid.logPoint_mono (Nat.succ_le_succ (Finset.mem_Ico.mp hl).1))
  have hl' : l+1 ≤ s.grid.k := d.between_lt hj hl
  rw [Mesh.logPoint,min_eq_left hl'] at hu
  have ht := (Real.log_le_log_iff (d.fit.pos hj.le) (Real.sqrt_pos.mpr
    (s.grid.pos _))).mp hu
  have hphase : -A + Real.log N/100 ≤ Tangent.Radii.phase N A θ j := by
    rw [←d.fit.time_zero]
    unfold Tangent.Radii.phase
    rw [Nat.cast_zero,sub_zero]
    exact sub_le_sub_left (mul_le_mul_of_nonneg_right
      (sub_le_self _ (Nat.cast_nonneg _)) d.fit.width.le) _
  refine (buffer_small s (lt_of_lt_of_le (Nat.succ_pos _) hl')).trans ?_
  refine le_trans (b:=κ*(Real.exp (-A + Real.log N/100)/2)) ?_
    (mul_le_mul_of_nonneg_left ((div_le_div_of_nonneg_right (Real.exp_le_exp.mpr hphase)
      (by norm_num : (0:ℝ) ≤ 2)).trans ((d.fit.brackets hj.le).1.trans ht)) hκ.le)
  rw [Real.exp_add]
  linarith only [mul_le_mul_of_nonneg_left hx (Real.exp_pos (-A)).le]

end Board
end Gauge
end Critical.Shield.Method.Vary

