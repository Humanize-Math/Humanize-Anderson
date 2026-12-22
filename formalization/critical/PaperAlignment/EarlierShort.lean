import PaperAlignment.EarlierLabels

/-! The initial range is polynomial in microscopic units. -/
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


variable {Z y : ℝ} {z : ℕ → Ω}
local notation "n₀" => (⌊A⌋₊:ℝ)


include d in
theorem short_radius (hB : 8*(2+1+B+1)*Real.exp 2 ≤ A) :
    (r₀)^2 ≤ A^3*s.grid.t 0 := by
  have ha := s.pos
  have hb := (s.start 0).hb
  have hh : 0 < 8*(2+1+B+1) := by linarith only [hb]
  have hl := (d.fit.brackets (Nat.zero_le _)).2
  rw [d.fit.time_zero,Real.exp_add] at hl
  have hp := Real.log_pos d.fit.positive
  have h₁ : Real.exp (Real.log N/100) ≤ A :=
    (Real.exp_le_exp.mpr (by linarith only [hp] : Real.log N/100 ≤ Real.log N)).trans
      ((Real.exp_log (zero_lt_one.trans d.fit.positive)).le.trans d.fit.low)
  have he : (Real.exp (-A))^2 ≤ A*s.grid.t 0 := by
    rw [s.grid.start,micro,record_length,←mul_div_assoc,le_div_iff₀ hh]
    refine le_trans ?_ (mul_le_mul_of_nonneg_right hB (Real.exp_pos _).le)
    rw [mul_comm _ (8*(2+1+B+1)),mul_assoc _ (Real.exp 2),←Real.exp_add,sq,←Real.exp_add]
    exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
      (by linarith only [Nat.floor_le s.pos.le])) hh.le
  refine (pow_le_pow_left₀ (d.fit.pos (Nat.zero_le _)).le
    (hl.trans (mul_le_mul_of_nonneg_left h₁ (Real.exp_pos _).le)) 2).trans ?_
  rw [mul_pow]
  exact (mul_le_mul_of_nonneg_right he (sq_nonneg _)).trans_eq (by ring)

include d in
theorem short_window (hk : k < endIndex)
    (hB : 8*(2+1+B+1)*Real.exp 2 ≤ A)
    (hl : rad k ≤ Real.exp y) (hu : Real.exp y ≤ rad (k+1))
    (hs : Real.exp y ≤ (n₀)^p*r₀) :
    let l := s.grid.firstFace y
    l < s.grid.k ∧ (Real.exp y)^2 ≤ A^(p*2+4)*s.startTime ∧
      s.grid.t (l+1) ≤ A^(p*2+4)*s.grid.t 0 := by
  intro l
  obtain ⟨e,_,h₁⟩ := d.shot_between hk hl hu
  have hj : l < s.grid.k := h₁.trans_lt (d.restart_level_open hk)
  have ha := s.pos
  have hb : 1+q.setup.g ≤ A := by linarith only [q.setup.step,q.setup.small,s.large]
  have he : s.grid.t l ≤ (Real.exp y)^2 := by
    have hh := (s.grid.onArc hj.le e.arc).before
    change s.grid.t l ≤ RealAxis.HeatSymbol.time (-y) at hh
    rwa [RealAxis.HeatSymbol.time,neg_neg] at hh
  have h₂ : (Real.exp y)^2 ≤ A^(p*2+3)*s.grid.t 0 := by
    have hh := hs.trans (mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (Nat.cast_nonneg _) (Nat.floor_le ha.le) _) (d.fit.pos (Nat.zero_le _)).le)
    refine (pow_le_pow_left₀ (Real.exp_pos _).le hh 2).trans ?_
    rw [mul_pow,←pow_mul,pow_add,mul_assoc]
    exact mul_le_mul_of_nonneg_left (d.short_radius hB) (by positivity)
  have h₃ : A*(A^(p*2+3)*s.grid.t 0) = A^(p*2+4)*s.grid.t 0 := by
    rw [←mul_assoc,←pow_succ']
  refine ⟨hj,?_,((s.grid.step l hj).2.trans
    ((mul_le_mul hb (he.trans h₂) (s.grid.pos _).le ha.le).trans_eq h₃))⟩
  rw [← show s.grid.t 0 = s.startTime from s.grid.start,←h₃]
  exact h₂.trans (le_mul_of_one_le_left ((sq_nonneg _).trans h₂) (by linarith only [s.large]))

end Board
end Gauge
end Critical.Shield.Method.Vary