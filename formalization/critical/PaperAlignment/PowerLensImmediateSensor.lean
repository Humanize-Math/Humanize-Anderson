import PaperAlignment.PowerLensImmediateResponse
import PaperAlignment.PowerLensImmediateGate

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance ulImmediateSensorulMildReadFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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



local notation "last" => s.grid.firstFace (-Critical.Budget.a*A)
local notation "obs" => s.grid.firstFace y
local notation "obsA" => d.point e
local notation "obsR" => Real.exp y

set_option Elab.async false
variable {σ : ℝ} (hσ : 0 < σ)

variable {i l k : ℕ}


variable [HeatRatio]
open Shot Tangent.FreeSum Alarm.OffBall
variable {r D v g : ℕ} {a₁ H κ G N₁ Q : ℝ} {X : TangentV} {E S : Set (ℕ → Ω)}
local notation "σ₀" => scaling w A (r₀) X


include d in
omit [StandardBorelSpace Ω] [Nonempty Ω] [HeatRatio] in
theorem immediate_sensors (hj : j < endIndex) (hy : rad j ≤ Real.exp y) :
    sensorRadius s (ind j) ≤ Real.exp y/A^19 := by
  have ha := s.pos
  have hr := d.fit.pos hj.le
  have hb : Real.sqrt (s.grid.t (ind j+1)) ≤ A*rad j := by
    refine Real.sqrt_le_iff.mpr ⟨by positivity,(d.level_bound hj.le).trans ?_⟩
    rw [mul_pow]
    exact mul_le_mul_of_nonneg_right
      (le_self_pow₀ (d.fit.positive.le.trans d.fit.low) (by decide)) (sq_nonneg _)
  unfold sensorRadius
  refine (div_le_div_of_nonneg_right
    (hb.trans (mul_le_mul_of_nonneg_left hy ha.le)) (by positivity)).trans_eq ?_
  field_simp; ring

include d in
omit [StandardBorelSpace Ω] [Nonempty Ω] in
theorem immediate_start {o : ℕ} (hreg : Regime C N θ)
    (hj : j < endIndex) (hy' : Real.exp y ≤ rad (j+1))
    (hstart : A^(o+32)*(r₀) ≤ Real.exp y) :
    A^28*s.startTime ≤ Real.exp y^2 ∧ A^o * s.grid.t 0 < s.grid.t (ind j+1) := by
  have hA := d.fit.positive.trans_le d.fit.low
  have hr := d.fit.pos (Nat.zero_le _)
  have hu : s.grid.t 0 ≤ (r₀)^2 := by
    have hh := (s.grid.onArc (s.scheduled d.fit d.small (Nat.zero_le _)).bound
      (s.scheduled d.fit d.small (Nat.zero_le _)).arc).before
    change s.grid.t (ind 0) ≤ RealAxis.HeatSymbol.time (-Real.log (r₀)) at hh
    rw [RealAxis.HeatSymbol.time,neg_neg,Real.exp_log hr] at hh
    exact (s.grid.increasing (Nat.zero_le _) (d.level_open (Nat.zero_le _)).le).trans hh
  have ha := s.pos
  constructor
  · rw [show s.startTime = s.grid.t 0 from s.grid.start.symm]
    refine le_trans ?_ (pow_le_pow_left₀ (by positivity) hstart 2)
    rw [mul_pow,←pow_mul]
    exact mul_le_mul (pow_le_pow_right₀ hA.le (by omega)) hu (s.grid.pos _).le (by positivity)
  have hn : Real.exp y ≤ A*rad j := by
    refine hy'.trans ?_
    simpa using immediate_rad d.fit hreg (Nat.le_succ j) hj
  have hp : A^(o+31)*(r₀) ≤ rad j := by
    apply le_of_mul_le_mul_left _ ha
    rw [←mul_assoc,←pow_succ']
    exact hstart.trans hn
  have hq := pow_le_pow_left₀ (by positivity) hp 2
  rw [mul_pow,←pow_mul] at hq
  exact lt_of_lt_of_le ((mul_lt_mul_of_pos_right (pow_lt_pow_right₀ hA
    (by omega : o < (o+31)*2)) (s.grid.pos 0)).trans_le
      (mul_le_mul_of_nonneg_left hu (by positivity)))
    (hq.trans (d.level_square hj.le le_rfl (d.level_open hj.le)))

theorem immediate_measured (hreg : Regime C N θ) (hn : 2 ≤ N)
    (hj : j < endIndex) (_hjk : j ≤ k) (hk : k ≤ j+1) (hy : rad j ≤ Real.exp y)
    (X : TangentV) (p : PT) :
    AEStronglyMeasurable (d.RecentVelocity hσ e k X p) ν₀ := by
  obtain ⟨i,hi,hend⟩ : ∃ i, i ≤ k ∧ motionEnd N A θ y k = Finset.Ico i k := by
    rcases immediate_index d.fit hreg hn hk hj.le (hk.trans hj) hy with
      ⟨i,hi,_,hend⟩ | he'
    · exact ⟨i,hi,hend⟩
    exact ⟨k,le_rfl,by simp [he']⟩
  have hf : d.RecentVelocity hσ e k X p = d.shortAnnularEntry hσ e i k X p := by
    funext z
    unfold RecentVelocity
    rw [hend]
    rfl
  rw [hf]
  exact ((d.shortRow_measured hσ (hk.trans hj) X e.bound e.arc p).sub
    (d.shortRow_measured hσ (hi.trans (hk.trans hj)) X e.bound e.arc p)).congr
      (d.shortAnnularEntry_eq hσ e hi (hk.trans hj) X p).symm


end Board
end Gauge
end Critical.Shield.Method.Vary
end
