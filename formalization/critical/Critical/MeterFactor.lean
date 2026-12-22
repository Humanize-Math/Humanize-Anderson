import Critical.MeterHilbert

/-! A uniformly bounded preimage for each of the two screen
corrections under a short isotropic heat operator. -/
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 520000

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

namespace Shot

variable {t : ℝ}

theorem warm_pos (ht : 0 < t) : 0 < t/16 := by positivity

private theorem gain (a : RealAxis.HeatSymbol) (ht : 0 < t) (k : Grid 4) :
    ‖((Real.exp (t/16*frequency k)*correctionSymbol t (a.ω k) : ℝ) : ℂ)‖ ≤ 2/t := by
  let x := a.ω k
  have hx : 0 < x := a.pos k
  have hf : 1+frequency k ≤ 2*x := a.lower k
  have he : Real.exp (t/16*frequency k) ≤ Real.exp (t*x/2) := by
    rw [Real.exp_le_exp]
    linarith only [mul_le_mul_of_nonneg_left hf ht.le,mul_pos ht hx,ht]
  have hc := correctionSymbol_pos ht hx
  rw [Complex.norm_real,Real.norm_of_nonneg (mul_pos (Real.exp_pos _) hc).le]
  refine (mul_le_mul_of_nonneg_right he hc.le).trans ?_
  have h₁ : correctionSymbol t x * (Real.exp (t*x)-1) = x :=
    div_mul_cancel₀ _ (sub_pos.mpr (Real.one_lt_exp_iff.mpr (mul_pos ht hx))).ne'
  have h₂ := (le_div_iff₀ ht).mp (show correctionSymbol t x ≤ 1/t from
    (correctionSymbol_le_inv_time ht hx).trans_eq (one_div _).symm)
  rw [le_div_iff₀ ht]
  apply le_of_mul_le_mul_right _ (Real.exp_pos (t*x/2))
  rw [mul_right_comm _ t,mul_right_comm (Real.exp _) (correctionSymbol _ _),
    ← Real.exp_add,add_halves]
  linarith only [Real.add_one_le_exp (t*x/2),h₂,congrArg (t*·) h₁]

def boost (a : RealAxis.HeatSymbol) (ht : 0 < t) : UnitTorusOperator :=
  torusFourierMultiplier _ (div_nonneg (by norm_num) ht.le) (gain a ht)

theorem boost_norm (a : RealAxis.HeatSymbol) (ht : 0 < t) : ‖boost a ht‖ ≤ 2/t :=
  torusFourierMultiplier_norm_le _ _ _

theorem heat_boost (a : RealAxis.HeatSymbol) (ht : 0 < t) (f : UnitTorusL2) :
    torusFourierHeat _ (warm_pos ht).le (boost a ht f) = Screen.corr a t f := by
  apply (torusOperatorFourierBasis 1).repr.injective
  ext k
  rw [torusFourierHeat_repr,boost,torusFourierMultiplier_repr,Screen.corr_repr a ht,
    ← mul_assoc,Complex.ofReal_mul,← mul_assoc,torusHeatSymbol,
    Complex.ofReal_exp]
  change Complex.exp (-((↑(t/16*frequency k) : ℂ))) *
    Complex.exp (↑(t/16*frequency k) : ℂ) * _ * _ = _
  rw [← Complex.exp_add,neg_add_cancel,Complex.exp_zero,one_mul]

end Shot
end Gauge
end Critical.Shield.Method.Vary
