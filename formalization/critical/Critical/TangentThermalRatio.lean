import Critical.TangentThermalStamp
import Critical.TangentThirdIteration
import Critical.TangentFlowSpaceNumbers

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance thermalRatioFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 1100000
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
variable {g H : ℝ}


open scoped ENNReal



local notation "Op" => UnitTorusOperator
local notation "PT" => UnitTorus × UnitTorus
local notation "Z" => ℕ → Ω

open Tangent.Even

open Shot.Thermal
local notation "H₀" => UnitTorusL2


omit [StandardBorelSpace Ω] [Nonempty Ω] in
theorem double_step (h : Regime C N θ) {i : ℕ} (hj : i+2 ≤ endIndex) {t : ℝ}
    (ht : t ∈ Icc (Real.log (rad (i+1))) (Real.log (rad (i+2)))) :
    4*(d.site (j:=i) (by omega)).S ≤ radiusTime t ∧
      radiusTime t/(d.site (j:=i) (by omega)).S ≤ (N^θ)^8 := by
  have hi : i+1 ≤ endIndex := by omega
  have hbase := d.fit.pos (j:=i) (by omega)
  have h₁ := d.fit.pos hi
  have h₂ := d.fit.pos hj
  have hl := (Real.log_le_iff_le_exp h₁).mp ht.1
  have hu := (Real.le_log_iff_exp_le h₂).mp ht.2
  obtain ⟨hl',_,hu'⟩ := h.bounds d.fit hi
  have hu₁ := (div_le_iff₀ hbase).mp hu'
  have hu₂ := (div_le_iff₀ h₁).mp (h.bounds d.fit hj).2.2
  have he : Real.exp t ≤ (N^θ)^4*rad i :=
    hu.trans (hu₂.trans ((mul_le_mul_of_nonneg_left hu₁ (sq_nonneg _)).trans_eq (by ring)))
  have hh : 2*rad i ≤ Real.exp t :=
    (mul_le_mul_of_nonneg_right (by norm_num : (2:ℝ) ≤ 16) hbase.le).trans
      (((le_div_iff₀ hbase).mp hl').trans hl)
  rw [d.site_time,radiusTime]
  refine ⟨(le_of_eq (show 4*rad i^2 = (2*rad i)^2 by ring)).trans
    (pow_le_pow_left₀ (by positivity) hh 2),?_⟩
  rw [div_le_iff₀ (by positivity)]
  exact (pow_le_pow_left₀ (Real.exp_pos _).le he 2).trans_eq (by ring)

theorem one_charge (h : Regime C N θ) (hg : 0 < w.2.1.2.1)
    (hq : w.2.1.2.1^2*N ≤ 64) (x X : TangentV) (hj : j < endIndex) :
    let z := h.geometry d.fit hg hq
    let p := z.budget h.ready
    d.charge hj.le X ≤ (N^θ)^2 * d.request p z.size x X (j+1) := by
  intro z p
  have he := Blocks.le_peak (p := p) (s := d.physicalReadings.series X) j hj.le
  change (load₀).D j X ≤ _ at he
  rw [d.reading_charge j hj.le X] at he
  have hz : 0 ≤ z.size := by
    change 0 ≤ w.2.1.2.1 * N^(-1/50:ℝ)
    have hn := zero_lt_one.trans_le h.ready.large
    positivity
  have hm : 0 ≤ Readings.size z.size x :=
    add_nonneg (mul_nonneg (abs_nonneg _) hz) (expense_nonneg _ _ _)
  have hp := d.request_pos p hz x X hj
  have hs : z.step j ^ (1/4:ℝ) ≤ (N^θ)^2 :=
    (Real.rpow_le_self_of_one_le (z.step_large j hj) (by norm_num)).trans (h.bounds d.fit hj).2.2
  refine he.trans (le_trans ?_ (mul_le_mul_of_nonneg_right hs hp))
  unfold request
  rw [←mul_assoc]
  change peak p _ * z.W j ≤ z.step j ^ (1/4:ℝ) * z.W (j+1) * _
  rw [z.step_pow j hj,mul_comm (peak p _)]
  exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_left hm) (z.positive j hj.le).le

theorem reach_cost {K : ℝ}  :
    ∀ᶠ N in atTop, ∀ {θ : ℝ}, θ ≤ 1/5000000000 →
      K*((N^θ)^8)^5*(N^θ)^2 ≤ Cubic.Warm.reach N/16 := by
  filter_upwards [eventually_ge_atTop (1:ℝ),
    (tendsto_rpow_atTop (show (0:ℝ) < 1/80000000 by norm_num)).eventually
      (eventually_ge_atTop (16*K))] with N hn hk θ ht
  have hp := zero_lt_one.trans_le hn
  rw [mul_assoc,show ((N^θ)^8)^5*(N^θ)^2=(N^θ)^42 by ring,
      ← Real.rpow_mul_natCast hp.le,le_div_iff₀ (by norm_num),mul_right_comm]
  rw [mul_comm K]
  refine (mul_le_mul hk (Real.rpow_le_rpow_of_exponent_le hn
    (show θ*↑(42:ℕ) ≤ 1/80000000 by push_cast; linarith)) (by positivity) (by positivity)).trans_eq ?_
  rw [←Real.rpow_add hp,Cubic.Warm.reach]
  norm_num

end Board
end Gauge
end Critical.Shield.Method.Vary
