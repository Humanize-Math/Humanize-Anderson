import PaperAlignment.PowerMicroGate
import PaperAlignment.PowerMicroHistory
import Critical.AnnulusBallBuffer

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

open Board

theorem buffer_constant (s : Gauge W φ m B A) (hj : 0 < s.grid.k) :
    s.buffer ≤ bufferPrice m φ B * Real.sqrt s.startTime := by
  let c := Critical.Collar.ratio (2+1) B
  have hp : 0 < c := Critical.Collar.ratio_pos (by norm_num) (s.start 0).hb
  have hc : Real.exp (-A)^2 ≤ c*(s.startTime/2) := by
    have hh := Critical.Collar.floor_ratio (by norm_num : (0:ℝ) ≤ 2+1) (s.start 0).hb
      (record s.pos (0:State)).i
    rw [record_scale] at hh
    exact hh
  have ht := s.startTime_pos
  have he : Real.exp (-A) ≤ Real.sqrt c * Real.sqrt s.startTime := by
    rw [← Real.sqrt_mul hp.le,Real.le_sqrt (Real.exp_pos _).le (by positivity)]
    exact hc.trans (mul_le_mul_of_nonneg_left (by linarith only [ht]) hp.le)
  have hf : 0 ≤ bufferFactor m φ := φ.radius_nonneg.trans (le_max_left _ _)
  exact (buffer_small s hj).trans ((mul_le_mul_of_nonneg_right he hf).trans_eq (mul_right_comm _ _ _))

theorem mesh_geometric (s : Gauge W φ m B A) (hj : j < s.grid.k) :
    (1+q.setup.g)^j*s.startTime = s.grid.t j := by
  induction j with
  | zero => rw [pow_zero,one_mul]; exact s.grid.start.symm
  | succ j ih =>
    rw [pow_succ',mul_assoc,ih (Nat.lt_of_succ_lt hj)]
    exact s.grid.full j hj

theorem early_steps (m : Method q.setup) (φ : UnitTorusMollifier) (B : ℝ)
    {κ : ℝ} (hκ : 0 < κ) :
    ∃ (L : ℝ) (K : ℕ), 0 < L ∧ ∀ {A : ℝ} {s : Gauge W φ m B A} {j : ℕ},
      j < s.grid.k → κ*Real.sqrt (s.grid.t (j+1)) < s.buffer →
      j ≤ K ∧ Real.sqrt (s.grid.t (j+1)) ≤ L*Real.sqrt s.startTime := by
  let L := max 1 (bufferPrice m φ B / κ)
  have hL : 0 < L := zero_lt_one.trans_le (le_max_left _ _)
  obtain ⟨K,hK⟩ := pow_unbounded_of_one_lt (L^2)
    (lt_add_of_pos_right (1:ℝ) q.setup.ratio)
  refine ⟨L,K,hL,?_⟩
  intro A s j hj he
  have hl : Real.sqrt (s.grid.t (j+1)) ≤ L*Real.sqrt s.startTime := by
    have hh := he.le.trans (buffer_constant s ((Nat.zero_le _).trans_lt hj))
    rw [← le_div_iff₀' hκ,mul_div_right_comm] at hh
    exact hh.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.sqrt_nonneg _))
  refine ⟨?_,hl⟩
  have hs := (Real.sqrt_le_iff.mp hl).2
  rw [mul_pow,Real.sq_sqrt s.startTime_pos.le] at hs
  have hh := ((s.grid.step j hj).1.trans hs)
  rw [← mesh_geometric s hj] at hh
  by_contra! h
  exact not_lt_of_ge (le_of_mul_le_mul_right hh s.startTime_pos)
    (hK.trans_le (pow_le_pow_right₀ (le_add_of_nonneg_right q.setup.ratio.le) h.le))

end Critical.Shield.Method.Vary.Gauge.Room
end
