import PaperAlignment.PowerPeakMoments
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


open Tangent.Even
local notation "ν₀" => (Seed.product P : Measure (ℕ → Ω))

theorem peak_weight (q : Plan β) {η : ℝ} (hη : 0 < η) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ A in atTop, ∃ n : ℕ, n ≠ 0 ∧ c*A ≤ (n:ℝ) ∧
      1 ≤ η*Real.sqrt A ∧ Real.sqrt (2*n) ≤ η*Real.sqrt A ∧
      Real.exp (-(β/2)*A) ≤ η^(2*n) := by
  let c := min (η^2/4) (β/(8*(|Real.log η|+1)))
  have hb := q.beta
  have hc : 0 < c := by unfold c; positivity
  have he : c*(8*(|Real.log η|+1)) ≤ β :=
    (le_div_iff₀ (by positivity)).mp (min_le_right _ _)
  have he' : c ≤ η^2/4 := min_le_left _ _
  refine ⟨c,hc,?_⟩
  filter_upwards [eventually_ge_atTop (1/c),eventually_ge_atTop (1:ℝ)] with A ha hA
  have h₀ := zero_lt_one.trans_le hA
  have hx : 1 ≤ c*A := (div_le_iff₀' hc).mp ha
  let n := ⌈c*A⌉₊
  have hl : c*A ≤ (n:ℝ) := Nat.le_ceil _
  have hn : (n:ℝ) ≤ 2*c*A := by linarith only [Nat.ceil_lt_add_one (mul_pos hc h₀).le,hx]
  have hu : Real.sqrt (2*n) ≤ η*Real.sqrt A := by
    refine Real.sqrt_le_iff.mpr ⟨by positivity,?_⟩
    rw [mul_pow,Real.sq_sqrt h₀.le]
    linarith only [hn,mul_le_mul_of_nonneg_right he' h₀.le]
  have hp : 0 < n := Nat.ceil_pos.mpr (mul_pos hc h₀)
  refine ⟨n,hp.ne',hl,(Real.one_le_sqrt.mpr (by linarith only [hl,hx])).trans hu,hu,?_⟩
  rw [← Real.exp_log hη,← Real.exp_nat_mul,Real.exp_le_exp]
  push_cast
  have hw := mul_le_mul_of_nonneg_right he h₀.le
  have hv := mul_le_mul_of_nonneg_right hn (abs_nonneg (Real.log η))
  have hh := mul_le_mul_of_nonneg_left (neg_le_abs (Real.log η)) (Nat.cast_nonneg (α:=ℝ) n)
  linarith only [hw,hv,hh,hx]
end Critical.Shield.Method.Vary.Gauge.Room
end
