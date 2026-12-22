import PaperAlignment.PowerMicroMiddle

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


open Board Board.Green Tangent.Even Tangent.Even.Pieces
variable {Y : Type} [MeasurableSpace Y] {μ : Measure Y} [IsFiniteMeasure μ]

def initialOrder (D : ℕ) := 2*(128*(D+36)+1)

theorem tail_relative {F : Y → ℝ} {p : ℕ} (hp : p ≠ 0) {U K : ℝ} (hK : 0 < K)
    (h : Bound μ p F (K*U)) : μ.real {z | K < F z} ≤ U^p := by
  have hh := (mul_meas_ge_le_integral_of_nonneg
    (.of_forall fun z => pow_nonneg (norm_nonneg (F z)) p)
    (h.mem.integrable_norm_pow hp) (K^p)).trans (h.moment hp)
  have he : {z | K < F z} ⊆ {z | K^p ≤ ‖F z‖^p} := fun z hz =>
    pow_le_pow_left₀ hK.le ((le_of_lt (show K < F z from hz)).trans (le_abs_self _)) _
  refine le_of_mul_le_mul_left ((mul_le_mul_of_nonneg_left (measureReal_mono he)
    (pow_nonneg hK.le p)).trans (hh.trans_eq ?_)) (by positivity)
  rw [mul_pow]

theorem initial_tail (D : ℕ) (C : ℝ) :
    ∀ᶠ A in atTop, ∀ {F : Y → ℝ}, Bound μ (2*initialOrder D) F (C/Real.sqrt A) →
      μ.real {z | A^(-1/8:ℝ)/2 < F z} ≤ Real.exp (-greenRate D A*A)/8 := by
  filter_upwards [eventually_ge_atTop (1:ℝ),
    (tendsto_rpow_atTop (by norm_num : (0:ℝ) < 1/8)).eventually (eventually_ge_atTop (2*C)),
    Real.tendsto_log_atTop.eventually (eventually_ge_atTop (8:ℝ))] with A ha hc hl F hF
  have hp := zero_lt_one.trans_le ha
  have he : C/Real.sqrt A ≤ A^(-1/8:ℝ)/2 * A^(-1/4:ℝ) := by
    rw [div_le_iff₀ (Real.sqrt_pos.mpr hp),Real.sqrt_eq_rpow,div_mul_eq_mul_div,
      div_mul_eq_mul_div,← Real.rpow_add hp,← Real.rpow_add hp]
    exact (le_div_iff₀' (by norm_num : (0:ℝ) < 2)).mpr (by norm_num; norm_num at hc; exact hc)
  have h₀ : 2*initialOrder D ≠ 0 := by unfold initialOrder;omega
  refine (tail_relative h₀ (by positivity : 0 < A^(-1/8:ℝ)/2) (hF.mono he)).trans ?_
  rw [le_div_iff₀ (by norm_num : (0:ℝ) < 8)]
  refine (mul_le_mul_of_nonneg_left (show 8 ≤ Real.exp 7 by
    linarith only [Real.add_one_le_exp 7]) (by positivity)).trans ?_
  rw [←Real.rpow_mul_natCast hp.le,Real.rpow_def_of_pos hp,←Real.exp_add,Real.exp_le_exp,
    neg_mul,greenRate,div_mul_cancel₀ _ hp.ne']
  unfold initialOrder
  push_cast
  linarith only [hl]
end Critical.Shield.Method.Vary.Gauge.Room
end
