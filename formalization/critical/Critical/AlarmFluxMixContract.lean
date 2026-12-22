import Critical.AlarmFluxMixMain
import Critical.AlarmFluxMixBudget

/-! Spatial L¹ control of the principal part of the mixed derivative.
The anisotropic heat average preserves the unit ball of bounded tests. -/
noncomputable section
namespace Critical.Shield.Alarm.OffBall.Source.Mark
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Method Set Mass
open scoped ENNReal FixedMass Topology InnerProductSpace NNReal
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 960000
set_option maxRecDepth 3400

open Stay.Source

theorem connector_cost (a : RealAxis.HeatSymbol) {G : KineticMatrix}
    (hG : matrixCube G (1/8)) (ha : a.ω = matrixSymbol G) (x : ℝ)
    (u : UnitTorusL2) : volumeCost (connector a x u) ≤ 2*radiusTime x * volumeCost u := by
  obtain ⟨w,hw,he⟩ := volumeCost_phase (connector a x u)
  have ht := Mass.pos x
  have hh : Mass.heat a (radiusTime x) w = heatAt G hG (radiusTime x) w := by
    apply (torusOperatorFourierBasis 1).repr.injective
    ext k
    rw [Mass.heat_repr a ht,heatAt,torusFourierMultiplier_repr,max_eq_right ht.le,ha]
  have hv := heat_maximum G hG _ ht.le w zero_le_one hw
  have hb : connector a x w = ((2*radiusTime x:ℝ):ℂ) • heatAt G hG (radiusTime x) w := by
    rw [connector,ContinuousLinearMap.smul_apply,Complex.coe_smul,hh]
  rw [← he]
  refine (Complex.re_le_norm _).trans ?_
  rw [← connector_symm,hb,inner_smul_left,norm_mul,Complex.norm_conj,Complex.norm_real,
    Real.norm_of_nonneg (by positivity : 0 ≤ 2*radiusTime x)]
  exact mul_le_mul_of_nonneg_left (volumeCost_pair hv _) (by positivity)

theorem factor_small (a : RealAxis.HeatSymbol) (x : ℝ) :
    |Mass.factor a x| ≤ 2*radiusTime x := by
  rw [abs_of_pos (show 0 < Mass.factor a x from Mass.multiplier_pos a x 0),Mass.factor]
  exact mul_le_of_le_one_right (mul_nonneg zero_le_two (Mass.pos _).le)
    (Real.exp_le_one_iff.mpr (by have := Mass.pos x; have := a.pos 0; first | positivity | nlinarith))

theorem principal_cost (a : RealAxis.HeatSymbol) {G : KineticMatrix}
    (hG : matrixCube G (1/8)) (ha : a.ω = matrixSymbol G) (x : ℝ)
    (u : UnitTorusL2) : volumeCost (principal a x u) ≤ 8*radiusTime x * volumeCost u := by
  rw [principal,ContinuousLinearMap.add_apply,ContinuousLinearMap.smul_apply,
    ContinuousLinearMap.smul_apply,ContinuousLinearMap.one_apply]
  refine (volumeCost_add_le _ _).trans ?_
  rw [volumeCost_smul,volumeCost_smul,Complex.norm_real,Real.norm_eq_abs,abs_mul,
    abs_of_pos zero_lt_two,show ‖(2:ℂ)‖ = 2 by norm_num]
  linarith only [connector_cost a hG ha x u,
    mul_le_mul_of_nonneg_right (factor_small a x) (volumeCost_pos u)]

theorem price_source {a : RealAxis.HeatSymbol} {G : KineticMatrix}
    (hG : matrixCube G (1/8)) (ha : a.ω = matrixSymbol G) (x : ℝ)
    (u v : UnitTorusL2) (m l b n : ℝ) :
    volumeCost (u + (m:ℂ) • principal a x v - ((l*m + b*n:ℝ):ℂ) • shapeKernel a x) ≤
      volumeCost u + |m| * (8*radiusTime x * volumeCost v) +
        (|l| * |m| + |b| * |n|)*(4*radiusTime x) := by
  refine (sub_price _ _).trans (add_le_add ((volumeCost_add_le _ _).trans ?_) ?_)
  · rw [volumeCost_smul,Complex.norm_real,Real.norm_eq_abs]
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_left
      (principal_cost a hG ha x v) (abs_nonneg _))
  rw [volumeCost_smul,Complex.norm_real,Real.norm_eq_abs]
  exact mul_le_mul ((abs_add_le _ _).trans_eq (by rw [abs_mul,abs_mul]))
    (shape_cost a hG ha x) (volumeCost_pos _) (by positivity)

end Critical.Shield.Alarm.OffBall.Source.Mark
