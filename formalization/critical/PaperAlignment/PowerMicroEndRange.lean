import PaperAlignment.PowerMicroEndPrefix
noncomputable section
namespace Critical.Shield.Method.Vary.Gauge.Room
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 650000
set_option synthInstance.maxHeartbeats 120000
variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {β N K B J : ℝ} {q : Plan β} {m : Method q.setup}
local notation "State" => Trajectory.Body
local notation "Input" => ℝ × State × State
local notation "UV" => UnitTorusL2
local notation "Op" => UnitTorusOperator
open MeanPath
variable {L R A M t ρ : ℝ} {w : Input} {s : Gauge W φ m B A} {j k : ℕ}
open Shot Alarm.OffBall Board.Micro


theorem late_terminal (hu : β ≤ 1/100000000) :
    ∀ᶠ A in atTop, ∀ {s : Gauge W φ m B A},
    A^28*s.startTime < Real.exp (-β*A)^2 := by
  have ht := tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (↑(28:ℕ):ℝ) (2-2*β)
    (by linarith only [hu])
  filter_upwards [ht.eventually (gt_mem_nhds (show (0:ℝ) < 1 by norm_num))]
    with A ha s
  have hs : s.startTime ≤ Real.exp (-A)^2 := by
    have hh := micro_sq_le (by norm_num : (0:ℝ) ≤ 2+1) (s.start 0).hb
      (record s.pos (0:State)).i
    rw [record_scale] at hh
    exact hh
  refine (mul_le_mul_of_nonneg_left hs (by positivity : 0 ≤ A^28)).trans_lt ?_
  rw [Real.rpow_natCast] at ha
  have hh := mul_lt_mul_of_pos_right ha (by positivity : 0 < Real.exp (-β*A)^2)
  have eh : Real.exp (-(2-2*β)*A)*Real.exp (-β*A)^2 = Real.exp (-A)^2 := by
    rw [sq,sq,← Real.exp_add,← Real.exp_add,← Real.exp_add]
    congr 1
    ring
  rwa [one_mul,mul_assoc,eh] at hh

theorem early_slot (hj : j ≤ s.grid.k) (ht : t ∈ s.grid.arc j)
    (hs : Real.exp t^2 ≤ A^28*s.startTime)
    (hl : A^28*s.startTime < Real.exp (-β*A)^2) : j < s.grid.k := by
  have he : s.grid.logPoint s.grid.k = -β*A := final_radius (s.sample 0)
  refine lt_of_le_of_ne hj (fun h => ?_)
  have hu : -β*A ≤ t := he.ge.trans (h ▸ ht.1)
  exact (not_le.mpr (hs.trans_lt hl)) (pow_le_pow_left₀ (Real.exp_pos _).le
    (Real.exp_le_exp.mpr hu) _)
end Critical.Shield.Method.Vary.Gauge.Room
end
