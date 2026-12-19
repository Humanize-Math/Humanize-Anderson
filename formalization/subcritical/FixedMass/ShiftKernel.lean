import FixedMass.DistributionNativeTopology
import FixedMass.ShiftCoordinates

open MeasureTheory PAM4D Set CountertermShift
open scoped FixedMass InnerProductSpace Topology

noncomputable section
namespace FixedMass
local instance : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

/-- Pair the product of two real Green modes with the constant mode. -/
theorem green_mode_constant (m : ℝ) (hm : 0 < m) (i j : RealTorusMode) :
    ⟪unitConstantMode,greenModeProduct m hm i j⟫_ℝ =
      (⟪complexRealTorusMode i, bareGreen m hm (bareGreen m hm (complexRealTorusMode j))⟫_ℂ).re := by
  let f := complexRealTorusMode
  have hr (k : RealTorusMode) :
      ∀ᵐ x ∂(volume : Measure UnitTorus), (bareGreen m hm (f k) x).im = 0 := by
    filter_upwards [realGreenMode_coe m hm k] with x hx
    rw [show f k = complexRealTorusMode k from rfl, hx, Complex.ofReal_im]
  have he : ⇑(greenModeProduct m hm i j) =ᵐ[(volume : Measure UnitTorus)]
      fun x => (bareGreen m hm (f i) x).re * (bareGreen m hm (f j) x).re := by
    filter_upwards [realGreenMode_coe m hm i, realGreenMode_coe m hm j,
      greenModeProduct_coe m hm i j] with x hi hj hx
    simp [f, hi,hj,hx]
  have hg := (Lp.memLp (greenModeProduct m hm i j)).ae_eq he
  have h : greenModeProduct m hm i j = greenProductTest m hm (f i) (f j) hg :=
    Lp.ext (he.trans (greenProductTest_coe m hm _ _ hg).symm)
  rw [h]
  exact inner_unitConstant_greenProductTest m hm _ _ (hr i) (hr j) hg

theorem green_square_pair (m : ℝ) (hm : 0 < m) (i j : RealTorusMode) :
    unitTorusOperatorPair (bareGreen m hm * bareGreen m hm) i j =
      ⟪unitConstantMode,greenModeProduct m hm i j⟫_ℝ := by
  unfold unitTorusOperatorPair
  simp only [ContinuousLinearMap.mul_apply, ← green_mode_constant]
  rw [greenModeProduct_symm m hm j i]
  ring

/-- A bounded operator changes every Fourier coefficient by a bounded amount. -/
theorem shifted_coeff_growth (D : UnitTorusKernelDistribution) (s : ℝ) (A : UnitTorusOperator) :
    ∃ b, (fun p : RealTorusMode × RealTorusMode =>
      D.coeff p - s * unitTorusOperatorPair A p.1 p.2) ∈
        distributionCoefficientBox unitTorusKernelWeight b := by
  obtain ⟨⟨n,M⟩,h⟩ := D.2
  obtain ⟨K,hK⟩ := exists_nat_gt (|s| * ‖A‖)
  refine ⟨(n,M+K), fun p _ => abs_le.mp ?_⟩
  have hp : |D.coeff p| ≤ M * unitTorusKernelWeight p ^ n := abs_le.mpr (h p (mem_univ p))
  change |D.coeff p - s * unitTorusOperatorPair A p.1 p.2| ≤
    ((M+K : ℕ) : ℝ) * unitTorusKernelWeight p ^ n
  rw [Nat.cast_add, add_mul]
  refine (abs_sub _ _).trans (add_le_add hp ?_)
  rw [abs_mul]
  exact (mul_le_mul_of_nonneg_left (unitTorusOperatorPair_abs_le A _ _) (abs_nonneg s)).trans
    (hK.le.trans (le_mul_of_one_le_right (Nat.cast_nonneg _) (one_le_pow₀ (one_le_unitTorusKernelWeight p))))

abbrev ShiftKernel := UnitTorusNativeKernelTestSpace →L[ℝ] ℝ
local instance : MeasurableSpace ShiftKernel := borel _
local instance : BorelSpace ShiftKernel := ⟨rfl⟩

/-- Distribution kernel of an operator, with the project convention for real tests. -/
def shiftKernel (A : UnitTorusOperator) : ShiftKernel :=
  unitTorusNativeStrongKernel (unitTorusOperatorDistribution A).1

theorem measurable_shiftKernel : Measurable shiftKernel :=
  continuous_unitTorusNativeStrongKernel.measurable.comp
    (measurable_subtype_coe.comp measurable_unitTorusOperatorDistribution)

theorem shift_of_coeff (D : UnitTorusKernelDistribution) (s : ℝ) (A : UnitTorusOperator) :
    unitTorusNativeStrongKernel (FourierDistribution.ofCoefficient
      (fun p => D.coeff p - s * unitTorusOperatorPair A p.1 p.2)) =
      unitTorusNativeStrongKernel D - s • shiftKernel A := by
  ext F
  simp only [shiftKernel, ContinuousLinearMap.sub_apply, ContinuousLinearMap.smul_apply,
    smul_eq_mul, unitTorusNativeStrongKernel_apply]
  let t := unitNativeProductTest F.value F.smooth
  unfold FourierDistribution.pair
  rw [FourierDistribution.coeff_ofCoefficient_of_growth (shifted_coeff_growth D s A)]
  have he (p : RealTorusMode × RealTorusMode) :
      (D.coeff p - s * unitTorusOperatorPair A p.1 p.2) * t.1 p =
      D.coeff p * t.1 p - s * ((unitTorusOperatorDistribution A).1.coeff p * t.1 p) := by
    rw [unitTorusOperatorDistribution_coeff, sub_mul, mul_assoc]
  change (∑' p, (D.coeff p - s * unitTorusOperatorPair A p.1 p.2) * t.1 p) = _
  simp_rw [he]
  rw [Summable.tsum_sub (D.pair_summable t) (((unitTorusOperatorDistribution A).1.pair_summable t).mul_left s),
    tsum_mul_left]

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

/-- Integrate any bounded continuous test of the full limiting kernel. -/
theorem translate_limit_kernel
    (W : WhiteNoiseLaw (volume : Measure UnitTorus) P)
    (U V : WhiteNoiseLaw (volume : Measure UnitTorus) (P.prod P))
    (hU : ∀ f p, U.evaluate f p = W.evaluate f p.1)
    (hV : ∀ f p, V.evaluate f p = W.evaluate f p.2)
    (m b d : ℝ) (hm : 0 < m) (F : BoundedContinuousFunction ShiftKernel ℝ) :
    (∫ p, F (unitTorusNativeStrongKernel (unitTorusGaussianKernel U V b m hm p).1) *
      weight d (W.evaluate (torusConstantNoiseTest 1) p.1) ∂P.prod P) =
    ∫ p, F (unitTorusNativeStrongKernel (unitTorusGaussianKernel U V b m hm p).1 -
      (d * b⁻¹) • shiftKernel (bareGreen m hm * bareGreen m hm)) ∂P.prod P := by
  let u (i : RealTorusMode × RealTorusMode) := b⁻¹ • greenModeProduct m hm i.1 i.2
  let v (i : RealTorusMode × RealTorusMode) :=
    independentCoefficient b • greenModeProduct m hm i.1 i.2
  let H (x : RealTorusMode × RealTorusMode → ℝ) :=
    F (unitTorusNativeStrongKernel (FourierDistribution.ofCoefficient x))
  have hH : Measurable H := F.continuous.measurable.comp
    (continuous_unitTorusNativeStrongKernel.measurable.comp FourierDistribution.measurable_ofCoefficient)
  have ht := translate_gaussian_coefficients W u v d H hH ⟨‖F‖, fun x => F.norm_coe_le_norm _⟩
  let D (p : Ω × Ω) := (unitTorusGaussianKernel U V b m hm p).1
  have hc : ∀ᵐ p ∂P.prod P, ∀ i, (D p).coeff i = W.evaluate (u i) p.1 + W.evaluate (v i) p.2 := by
    filter_upwards [ae_coeff_unitTorusGaussianKernel U V b m hm] with p hp i
    exact (hp i).trans (by simp [unitTorusGaussianPair, gaussianProbe, hU, hV, u, v])
  refine Eq.trans ?_ (ht.trans ?_)
  · apply integral_congr_ae
    filter_upwards [hc] with p hp
    have e : FourierDistribution.ofCoefficient (weight := unitTorusKernelWeight)
        (fun i => W.evaluate (u i) p.1 + W.evaluate (v i) p.2) = D p := by
      rw [← funext hp]
      exact FourierDistribution.coeff_injective
        (FourierDistribution.coeff_ofCoefficient_of_growth (D p).2)
    dsimp only [H]
    rw [e]
  · apply integral_congr_ae
    filter_upwards [hc] with p hp
    change H _ = F (unitTorusNativeStrongKernel (D p) - _)
    rw [← shift_of_coeff]
    apply congrArg H
    funext i
    rw [hp i, green_square_pair]
    unfold u
    rw [real_inner_smul_right, mul_assoc]

end FixedMass
