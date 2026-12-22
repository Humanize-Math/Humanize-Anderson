import Critical.RadialCompareExpansion
import Critical.ContactVolumeControl

/-! The two measured means differ by the expected squared norm of
one filtered column. This estimate holds at a fixed physical point. -/
noncomputable section
namespace Critical.Trajectory.FirstContact.Contact
open PAM4D FixedMass MeasureTheory Modes Readout RealAxis RealAxis.HeatSymbol Filter Topology
open scoped FixedMass InnerProductSpace ComplexConjugate
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 420000

variable {Ω : Type} [MeasurableSpace Ω] {δ ε t x u g L : ℝ} {G₀ : KineticMatrix}
  (y : Contact Ω δ)


local notation "e₀" => torusOperatorMode 1 (0:Grid 4)
open Shield.Alarm

variable (Q : ProbabilityMeasure Ω) (hc : HeatBudget.Controlled y.field)

local notation "μ" => (Q : Measure Ω)

include hc in
theorem filter_integrable : Integrable (fun z => ‖y.filterProbe z‖^2) μ := by
  obtain ⟨B,hB,h⟩ := hc.bound
  refine Integrable.mono' (integrable_const ((y.S * (B * ‖e₀‖))^2))
    (y.filter_measurable.norm.pow_const _).aestronglyMeasurable (.of_forall fun z => ?_)
  rw [Real.norm_of_nonneg (sq_nonneg _)]
  refine pow_le_pow_left₀ (norm_nonneg _) ?_ _
  rw [filterProbe,norm_smul,Complex.norm_real,Real.norm_of_nonneg y.positive.le]
  exact mul_le_mul_of_nonneg_left (((y.filterOp.le_opNorm _).trans
    (mul_le_of_le_one_left (norm_nonneg _) y.filter_norm)).trans (h z _)) y.positive.le

include hc in
theorem scalar_comparison {hG : matrixCube G₀ (1/8)} (ha : y.a = matrixHeat G₀ hG)
    (hd : δ ≤ 1) (he : 0 ≤ ε) (hu : ε ≤ δ/1024) (h : matrixCube G₀ ε) :
    |(y.mean Q 0 0).re - y.S*y.physicalMean μ| ≤
      1024*ε*(∫ z, ‖y.filterProbe z‖^2 ∂μ) := by
  have ht := y.positive
  have hb := y.base_pos
  have hp := y.pos
  have h₁ : Screen.Near y.a δ := by
    rw [ha]
    exact matrixHeat_near hG hp (fun i j => (h i j).trans (by linarith only [hu,hp]))
  obtain ⟨B,hB,heq⟩ := y.split_operator ha he (by linarith only [hu,hd]) h
  let X := Kernel.constant y.field
  let Y (z) := (⟪e₀,y.fixedG z e₀⟫_ℂ).re
  have hm : (y.mean Q 0 0).re = y.S * (∫ z, X z ∂μ) := by
    unfold mean
    simp_rw [y.entry_re]
    rw [integral_const_mul,integral_complex_ofReal,← Complex.ofReal_mul,Complex.ofReal_re]
  have hi : Integrable X μ := by
    obtain ⟨C,_,hh⟩ := hc.bound
    have hm' : Measurable X :=
      Complex.continuous_re.measurable.comp ((innerSL ℂ e₀).measurable.comp (hc.meas _))
    exact Integrable.mono' (integrable_const (‖e₀‖*(C*‖e₀‖)))
      hm'.aestronglyMeasurable (.of_forall fun z =>
        ((Real.norm_eq_abs _).trans_le (Complex.abs_re_le_norm _)).trans ((norm_inner_le_norm _ _).trans
          (mul_le_mul_of_nonneg_left (hh z _) (norm_nonneg _))))
  have hj : Integrable Y μ := by
    have hm' : Measurable Y := Complex.continuous_re.measurable.comp
      ((innerSL ℂ e₀).measurable.comp ((y.fixed_measurable h₁ hd).apply_continuousLinearMap e₀))
    refine Integrable.mono' (integrable_const (‖e₀‖*((y.S/(δ/2))*‖e₀‖)))
      hm'.aestronglyMeasurable (.of_forall fun z => ?_)
    exact ((Real.norm_eq_abs _).trans_le (Complex.abs_re_le_norm _)).trans ((norm_inner_le_norm _ _).trans
      (mul_le_mul_of_nonneg_left (((y.fixedG z).le_opNorm _).trans
        (mul_le_mul_of_nonneg_right (y.fixed_spec h₁ hd z).2 (norm_nonneg _))) (norm_nonneg _)))
  have hh : ‖∫ z, Y z - y.base - y.base^2 * X z ∂μ‖ ≤
      ∫ z, 1024*ε/y.S*y.base^2*‖y.filterProbe z‖^2 ∂μ := by
    refine norm_integral_le_of_norm_le ((y.filter_integrable Q hc).const_mul _) ?_
    exact .of_forall fun z => (Real.norm_eq_abs _).trans_le
      (y.scalar_perturbation (y.zero_frequency ha) h₁ hd he hu B hB heq z)
  rw [Real.norm_eq_abs,integral_sub (show Integrable (fun z => Y z - y.base) μ from hj.sub (integrable_const _)) (hi.const_mul _),
    integral_sub hj (integrable_const _),integral_const,show (Q : Measure Ω).real Set.univ = 1 by simp,one_smul,
    integral_const_mul,integral_const_mul] at hh
  rw [hm,physicalMean,abs_sub_comm]
  change |y.S * (((∫ z, Y z ∂μ) - y.base)/y.base^2) - y.S * (∫ z, X z ∂μ)| ≤ _
  rw [show y.S * (((∫ z, Y z ∂μ) - y.base)/y.base^2) - y.S * (∫ z, X z ∂μ) =
      (y.S/y.base^2)*((∫ z, Y z ∂μ) - y.base - y.base^2*(∫ z, X z ∂μ)) by field_simp; ring,
    abs_mul,abs_of_pos (div_pos ht (sq_pos_of_pos hb))]
  refine (mul_le_mul_of_nonneg_left hh (by positivity)).trans_eq ?_
  field_simp
  ring


end Critical.Trajectory.FirstContact.Contact
