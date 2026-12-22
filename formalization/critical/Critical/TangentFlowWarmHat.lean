import Critical.TangentThirdWarmMode
import Critical.TangentFlowGuardPhysical


noncomputable section
namespace Critical.Tangent.Cubic
open PAM4D FixedMass MeasureTheory Modes Filter Topology
open scoped FixedMass InnerProductSpace ComplexConjugate
local instance ovNextFlowWarmHatFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 320000
local notation "I" => PAM4D.Grid 4
variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}
variable {t : ℝ} {a : RealAxis.HeatSymbol}

open Shield.Alarm.Mass (radiusTime multiplier multiplier_pos pos)

open Shield.Alarm.Mass (green heat connector deriv_green heat_repr multiplier_sum)
local notation "H" => UnitTorusL2
local notation "Op" => UnitTorusOperator
local notation "e" => torusOperatorMode 1

namespace Warm
variable {s : ℝ}

def factor (a : RealAxis.HeatSymbol) (s : ℝ) (k : I) :=
  s / cutoffGreenSymbol s (a.ω k) * leg (s/2) k

theorem factor_bound (a : RealAxis.HeatSymbol) (hs : 0 < s) (hu : s ≤ 1) (k : I) :
    ‖(factor a s k:ℂ)‖ ≤ 128 := by
  have hp := a.pos k
  have hK := cutoffGreenSymbol_pos hs hp
  have hf : 0 ≤ frequency k := squareSum_nonneg _
  have hx : s/cutoffGreenSymbol s (a.ω k) ≤ 2*(1+s*frequency k) := by
    have hr : 1/cutoffGreenSymbol s (a.ω k) = a.ω k + correctionSymbol s (a.ω k) := by
      rw [div_eq_iff hK.ne',mul_comm,cutoffGreenSymbol_mul_regularized hs hp]
    rw [div_eq_mul_inv,← one_div (cutoffGreenSymbol _ _),hr]
    refine (mul_le_mul_of_nonneg_left (add_le_add (a.upper k)
      (correctionSymbol_le_inv_time hs hp)) hs.le).trans ?_
    rw [mul_add,mul_inv_cancel₀ hs.ne']
    linarith only [hu]
  rw [Complex.norm_real,factor,leg,Real.norm_of_nonneg (by positivity)]
  have he : 2*(1+s*frequency k) ≤ 128*Real.exp (s/2/32*frequency k) := by
    linarith only [Real.add_one_le_exp (s/2/32*frequency k)]
  refine (mul_le_mul_of_nonneg_right (hx.trans he) (Real.exp_pos _).le).trans_eq ?_
  rw [mul_assoc,← Real.exp_add,neg_mul,add_neg_cancel,Real.exp_zero,mul_one]

def hat (a : RealAxis.HeatSymbol) (hs : 0 < s) (hu : s ≤ 1) : Op :=
  torusFourierMultiplier _ (by norm_num : (0:ℝ) ≤ 128) (factor_bound a hs hu)

theorem hat_norm (a : RealAxis.HeatSymbol) (hs : 0 < s) (hu : s ≤ 1) :
    ‖hat a hs hu‖ ≤ 128 := torusFourierMultiplier_norm_le _ _ _

theorem hat_mode (a : RealAxis.HeatSymbol) (hs : 0 < s) (hu : s ≤ 1) (k : I) :
    hat a hs hu (e k) = (factor a s k:ℂ) • e k := by
  apply (torusOperatorFourierBasis 1).repr.injective
  ext j
  rw [hat,torusFourierMultiplier_repr]
  simp only [map_smul, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, ← torusOperatorFourierBasis_apply,
    HilbertBasis.repr_self, lp.coeFn_single, Pi.single_apply]
  split_ifs with hj
  · subst j; rfl
  · simp

theorem leg_half (s : ℝ) (i : I) : leg (s/2) i * leg (s/2) i = leg s i := by
  rw [leg,leg,← Real.exp_add]; ring_nf

end Warm

end Critical.Tangent.Cubic
