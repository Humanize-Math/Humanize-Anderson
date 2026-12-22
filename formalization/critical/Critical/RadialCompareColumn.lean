import Critical.RadialCompareIntegral
import Critical.RadialCompareCovariance

/-! The mean contributes only at frequency zero. The remaining
Fourier coefficients are bounded by the anchored pair integral. -/
noncomputable section
namespace Critical.Trajectory.FirstContact.Contact
open PAM4D FixedMass MeasureTheory Modes Readout RealAxis RealAxis.HeatSymbol Filter Topology
open scoped FixedMass InnerProductSpace ComplexConjugate
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 420000

variable {Ω : Type} [MeasurableSpace Ω] {δ ε t x u g L : ℝ} {G₀ : KineticMatrix}
  (y : Contact Ω δ)


open Stay Shield.Alarm.Mass.Force
variable (Q : ProbabilityMeasure Ω) (b : Source Q y.d y.S)
  (ha : y.a = matrixHeat b.G b.cube) (h : Covariant Q y.unsmoothed)
  (hc : HeatBudget.Controlled y.field)

local notation "μ" => (Q : Measure Ω)

private theorem bridge_eig (k : Grid 4) :
    y.a.F y.s (torusOperatorMode 1 k) = (y.a.bridge y.s k:ℂ) • torusOperatorMode 1 k := by
  apply (torusOperatorFourierBasis 1).repr.injective
  ext l
  rw [F,torusFourierMultiplier_repr,map_smul,lp.coeFn_smul,Pi.smul_apply,smul_eq_mul]
  by_cases hl : l = k
  · rw [hl]
  rw [HilbertBasis.repr_apply_apply,torusOperatorFourierBasis_apply,
    (torusOperatorMode_orthonormal 1).inner_eq_zero hl,mul_zero,mul_zero]

include h in
theorem mean_off_zero {k : Grid 4} (hk : k ≠ 0) :
    ⟪torusOperatorMode 1 k,b.M (torusOperatorMode 1 0)⟫_ℂ = 0 := by
  have he := (y.rawSource Q b).diagonal h 0 k hk
  rw [y.mean_factor Q b,ContinuousLinearMap.mul_apply,ContinuousLinearMap.mul_apply,
    ← y.a.sym_F,y.bridge_eig,y.bridge_eig,map_smul,inner_smul_left,inner_smul_right,
    (y.rawSource Q b).M_apply,← integral_inner ((y.rawSource Q b).integrable_apply _),
    he,mul_zero,mul_zero]

include h ha in
theorem column_eq {k : Grid 4} (hk : k ≠ 0) (z : Ω) :
    (torusOperatorFourierBasis 1).repr (y.filterProbe z) k =
      (Real.exp (y.S*(3/16*y.a.ω k + 1/2)):ℂ) * b.coeff k 0 z := by
  have hz := y.zero_frequency ha
  have he : Real.exp (y.S*(3/16*y.a.ω k + 1/2)) * (y.leg k*y.leg 0) = y.filterSymbol k := by
    rw [leg,leg,hz,freeHeatSymbol,freeHeatSymbol,filterSymbol,if_neg hk,
      ← Real.exp_add,← Real.exp_add]
    congr 1
    ring
  rw [Source.coeff,Source.W,ContinuousLinearMap.sub_apply,inner_sub_right,
    y.mean_off_zero Q b h hk,sub_zero,y.element,← mul_assoc,← Complex.ofReal_mul,he]
  rw [filterProbe,map_smul,lp.coeFn_smul,Pi.smul_apply,smul_eq_mul,
    filterOp,torusFourierMultiplier_repr,HilbertBasis.repr_apply_apply,
    torusOperatorFourierBasis_apply,fieldEntry,mul_left_comm]

def column (k : Grid 4) (z : Ω) :=
  ‖(torusOperatorFourierBasis 1).repr (y.filterProbe z) k‖^2

include h ha hc in
theorem column_integral (r : Rates) (hs : y.S ≤ Real.log 2)
    (hp : (∫ z, ‖tensor (I := Fin 2) μ y.field (-y.s) z‖) ≤ r.L*g^2/2)
    (k : Grid 4) :
    (∫ z, y.column k z ∂μ) ≤
      (r.L*g^2)*y.S^2*Real.exp (-(y.S/8)*matrixSymbol b.G k) := by
  have hl : 0 ≤ r.L := zero_le_one.trans r.large
  by_cases hk : k = 0
  · have he (z) : y.column k z = 0 := by
      rw [hk,column,filterProbe,map_smul,lp.coeFn_smul,Pi.smul_apply,smul_eq_mul,
        filterOp,torusFourierMultiplier_repr]
      simp [filterSymbol]
    simp_rw [he,integral_zero]
    positivity
  have he (z) : y.column k z =
      Real.exp (y.S*(3/8*y.a.ω k + 1)) * ‖b.coeff k 0 z‖^2 := by
    rw [column,y.column_eq Q b ha h hk,norm_mul,Complex.norm_real,
      Real.norm_of_nonneg (Real.exp_pos _).le,mul_pow,sq (Real.exp _),← Real.exp_add]
    congr 2
    ring
  simp_rw [he,integral_const_mul]
  refine (mul_le_mul_of_nonneg_left (y.coefficient_square Q b ha hc r hp k)
    (Real.exp_pos _).le).trans ?_
  have hw : y.a.ω k = matrixSymbol b.G k := by rw [ha]; rfl
  rw [← mul_assoc,← Real.exp_add,hw,show y.S*(3/8*matrixSymbol b.G k+1) +
    -(y.S/2)*(matrixSymbol b.G k+1) = y.S/2 + -(y.S/8)*matrixSymbol b.G k by ring,Real.exp_add]
  have h₀ : Real.exp (y.S/2) ≤ 2 :=
    (Real.exp_le_exp.mpr ((half_le_self y.positive.le).trans hs)).trans_eq (Real.exp_log (by norm_num))
  exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h₀
    (Real.exp_pos _).le) (by positivity)).trans_eq (by ring)


end Critical.Trajectory.FirstContact.Contact
