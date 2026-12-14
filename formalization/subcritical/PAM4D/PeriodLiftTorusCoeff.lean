import PAM4D.PeriodLiftReindex
import PAM4D.TorusBoundedIntegralKernel

/-! Identification of a cell coefficient with the product-endpoint
operator Fourier coefficient, including the second endpoint sign. -/

open AddCircle Function MeasureTheory
open scoped BigOperators ENNReal InnerProductSpace ComplexConjugate

noncomputable section

namespace PAM4D

variable {L : ℝ} [Fact (0 < L)]

def periodLiftOperatorGrid (k l : Grid 4) : Grid 8 := periodLiftEndpointJoin ℤ (k,-l)

def periodLiftTorusKernel (L : ℝ) (K : PAMTorus L × PAMTorus L → ℂ) (u : Coordinates 8) : ℂ :=
  let x := (periodLiftEndpointJoin ℝ).symm u
  K (torusProjection4 L x.1, torusProjection4 L x.2)

private theorem periodLiftTorusMode_projection (k : Grid 4) (x : Coordinates 4) :
    torusOperatorModeFn L k (torusProjection4 L x) =
      (L⁻¹ ^ (2 : ℕ) : ℂ) * periodLiftCharacter (gridPoint (2*Real.pi/L) k) x := by
  unfold torusOperatorModeFn torusProjection4 periodLiftCharacter
  push_cast
  congr 1
  simp only [fourier_coe_apply, ← Complex.exp_sum]
  congr 1
  simp only [gridPoint, Complex.ofReal_sum, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro j _
  push_cast
  ring

private theorem periodLiftCharacter_conj {n : ℕ} (p x : Coordinates n) :
    conj (periodLiftCharacter p x) = periodLiftCharacter (-p) x := by
  unfold periodLiftCharacter
  rw [← Complex.exp_conj, map_mul, Complex.conj_ofReal, Complex.conj_I, mul_neg,
    ← neg_mul, ← Complex.ofReal_neg, ← Finset.sum_neg_distrib]
  simp only [Pi.neg_apply, neg_mul]

omit [Fact (0 < L)] in
private theorem periodLiftCharacter_operatorGrid (k l : Grid 4) (x y : Coordinates 4) :
    conj (periodLiftCharacter (gridPoint (2*Real.pi/L) (periodLiftOperatorGrid k l))
        (periodLiftEndpointJoin ℝ (x,y))) =
      conj (periodLiftCharacter (gridPoint (2*Real.pi/L) k) x) *
        periodLiftCharacter (gridPoint (2*Real.pi/L) l) y := by
  rw [periodLiftCharacter_conj, periodLiftCharacter_conj]
  unfold periodLiftCharacter
  rw [← Complex.exp_add, ← add_mul, ← Complex.ofReal_add]
  congr 3
  rw [Fin.sum_univ_add (a := 4) (b := 4)]
  simp only [gridPoint, periodLiftOperatorGrid, periodLiftEndpointJoin_castAdd,
    periodLiftEndpointJoin_natAdd, Pi.neg_apply, Int.cast_neg, mul_neg, neg_neg]

private theorem boundedIntegralKernelOperatorCoeff_integral
    {K : PAMTorus L × PAMTorus L → ℂ} (hK : Measurable K)
    {B : ℝ} (hB : 0 ≤ B) (hBound : ∀ z, ‖K z‖ ≤ B) (k l : Grid 4) :
    torusOperatorKernelCoeff (boundedIntegralKernelOperator hK hB hBound) k l =
      ∫ z : PAMTorus L × PAMTorus L, conj (torusOperatorModeFn L k z.1) *
        K z * torusOperatorModeFn L l z.2
        ∂((volume : Measure (PAMTorus L)).prod volume) := by
  have hM (k : Grid 4) : Measurable (torusOperatorModeFn L k) := by
    unfold torusOperatorModeFn
    exact measurable_const.mul (Finset.measurable_prod _ fun j _ =>
      (fourier (k j)).continuous.measurable.comp (measurable_pi_apply j))
  have hd (k : Grid 4) (x : PAMTorus L) : ‖torusOperatorModeFn L k x‖ = L⁻¹ ^ 2 := by
    unfold torusOperatorModeFn
    have hD (j : Fin 4) : ‖fourier (k j) (x j)‖ = 1 := Circle.norm_coe _
    simp only [norm_mul, norm_prod, Complex.norm_real, hD, Finset.prod_const_one, mul_one]
    exact Real.norm_of_nonneg (sq_nonneg _)
  let A (z : PAMTorus L × PAMTorus L) := conj (torusOperatorModeFn L k z.1) * K z *
    torusOperatorModeFn L l z.2
  have hA : Measurable A := ((Complex.continuous_conj.measurable.comp
    ((hM k).comp measurable_fst)).mul hK).mul ((hM l).comp measurable_snd)
  have hIA : Integrable A ((volume : Measure (PAMTorus L)).prod volume) := by
    refine (integrable_const (L⁻¹ ^ 2 * B * L⁻¹ ^ 2)).mono'
      hA.aestronglyMeasurable (.of_forall fun z => ?_)
    simp only [A, norm_mul, Complex.norm_conj, hd]
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (hBound z) (sq_nonneg _)) (sq_nonneg _)
  rw [torusOperatorKernelCoeff, L2.inner_def, integral_prod _ hIA]
  apply integral_congr_ae
  filter_upwards [torusOperatorMode_coe (L := L) k,
    boundedIntegralKernelOperator_coe hK hB hBound (torusOperatorMode L l)] with x hx hJ
  rw [RCLike.inner_apply', hx, hJ, boundedIntegralKernelFn, ← integral_const_mul]
  apply integral_congr_ae
  filter_upwards [torusOperatorMode_coe (L := L) l] with y hy
  rw [hy]
  exact (mul_assoc _ _ _).symm

theorem periodLiftCellFourierCoeff_boundedIntegralKernel
    {K : PAMTorus L × PAMTorus L → ℂ} (hK : Measurable K)
    {B : ℝ} (hB : 0 ≤ B) (hBound : ∀ z, ‖K z‖ ≤ B) (k l : Grid 4) (t : ℝ) :
    periodLiftCellFourierCoeff L (fun z : ℝ × Coordinates 8 => periodLiftTorusKernel L K z.2)
      (periodLiftOperatorGrid k l) t =
      torusOperatorKernelCoeff (boundedIntegralKernelOperator hK hB hBound) k l := by
  rw [periodLiftCellFourierCoeff, boundedIntegralKernelOperatorCoeff_integral hK hB hBound]
  let p := periodLiftProjection (n := 4) L
  let pp := fun z : Coordinates 4 × Coordinates 4 => (p z.1,p z.2)
  have hp : MeasurePreserving p (periodLiftCellMeasure L) volume := periodLiftProjection_measurePreserving 4 L
  have hpp := hp.prod hp
  let A (z : PAMTorus L × PAMTorus L) := conj (torusOperatorModeFn L k z.1) *
    K z * torusOperatorModeFn L l z.2
  have hA : Measurable A := by
    have hM (k : Grid 4) : Measurable (torusOperatorModeFn L k) := by
      unfold torusOperatorModeFn
      exact measurable_const.mul (Finset.measurable_prod _ fun j _ =>
        (fourier (k j)).continuous.measurable.comp (measurable_pi_apply j))
    exact ((Complex.continuous_conj.measurable.comp ((hM k).comp measurable_fst)).mul hK).mul
      ((hM l).comp measurable_snd)
  have hAcomp : (∫ z, A z ∂((volume : Measure (PAMTorus L)).prod volume)) =
      ∫ z, A (pp z) ∂((periodLiftCellMeasure (n := 4) L).prod (periodLiftCellMeasure L)) := by
    rw [← hpp.map_eq, integral_map hpp.measurable.aemeasurable hA.aestronglyMeasurable]
    rfl
  change (Real.sqrt (L⁻¹ ^ (8 : ℕ)) : ℂ) *
      (∫ x, conj (periodLiftCharacter (gridPoint (2*Real.pi/L) (periodLiftOperatorGrid k l)) x) *
        periodLiftTorusKernel L K x ∂periodLiftCellMeasure L) = ∫ z, A z ∂_
  rw [← (periodLiftEndpointJoin_measurePreserving_cell (Fact.out : 0 < L)).integral_comp',
    hAcomp, ← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with z
  have hS : Real.sqrt (L⁻¹ ^ (8 : ℕ)) = L⁻¹ ^ (4 : ℕ) := by
    rw [show (8 : ℕ) = 4*2 by decide, pow_mul,
      Real.sqrt_sq (pow_nonneg (inv_nonneg.mpr (Fact.out : 0 < L).le) _)]
  have hFour : (Real.sqrt (L⁻¹ ^ (8 : ℕ)) : ℂ) = L⁻¹ ^ (2 : ℕ) * L⁻¹ ^ (2 : ℕ) := by
    rw [hS]
    push_cast
    ring
  change (Real.sqrt (L⁻¹ ^ (8 : ℕ)) : ℂ) *
    (conj (periodLiftCharacter (gridPoint (2*Real.pi/L) (periodLiftOperatorGrid k l))
      (periodLiftEndpointJoin ℝ z)) * periodLiftTorusKernel L K (periodLiftEndpointJoin ℝ z)) =
    conj (torusOperatorModeFn L k (torusProjection4 L z.1)) *
        K (torusProjection4 L z.1,torusProjection4 L z.2) *
      torusOperatorModeFn L l (torusProjection4 L z.2)
  rw [hFour, periodLiftCharacter_operatorGrid, periodLiftTorusMode_projection,
    periodLiftTorusMode_projection]
  simp only [periodLiftTorusKernel, MeasurableEquiv.symm_apply_apply, map_mul, map_pow,
    map_inv₀, Complex.conj_ofReal]
  ring

end PAM4D
