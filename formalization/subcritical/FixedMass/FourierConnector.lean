import FixedMass.LogScaleFlow
import PAM4D.HeatOrigin
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-! The Fourier insertion in the two kernel flow equations at a fixed
positive cutoff time. -/

open MeasureTheory PAM4D
open scoped BigOperators ENNReal InnerProductSpace

noncomputable section
namespace FixedMass

local instance : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

def heatConnectorWeight (m τ : ℝ) (k : Grid 4) : ℝ :=
  2 * τ * freeHeatSymbol τ (massiveFrequency m k)

theorem heatConnectorWeight_nonneg {m τ : ℝ} (hτ : 0 ≤ τ) (k : Grid 4) :
    0 ≤ heatConnectorWeight m τ k := mul_nonneg (by positivity) (Real.exp_pos _).le

theorem hasSum_heatConnector {m r₀ : ℝ} (hr : 0 < r₀) (s : ℝ)
    (A B : UnitTorusOperator) (f g : UnitTorusL2) :
    HasSum (fun k : Grid 4 ↦
      (heatConnectorWeight m (cutoffTime r₀ s) k : ℂ) *
        (⟪f, A (torusOperatorFourierBasis 1 k)⟫_ℂ *
          ⟪torusOperatorFourierBasis 1 k, B g⟫_ℂ))
      ⟪f, (A * cutoffHeatLog m hr s * B) g⟫_ℂ := by
  let e := torusOperatorFourierBasis 1
  let τ := cutoffTime r₀ s
  let H := cutoffHeatLog m hr s
  let L : UnitTorusL2 →L[ℂ] ℂ := (innerSL ℂ f).comp A
  have h := (e.hasSum_repr (H (B g))).mapL L
  have hCoeff (k : Grid 4) : e.repr (H (B g)) k =
      (heatConnectorWeight m τ k : ℂ) * ⟪e k, B g⟫_ℂ := by
    change e.repr (((2 * τ : ℝ) : ℂ) • massiveHeat m τ (cutoffTime_pos hr s) (B g)) k = _
    rw [map_smul, lp.coeFn_smul, Pi.smul_apply, massiveHeat_repr]
    rw [HilbertBasis.repr_apply_apply]
    simp only [heatConnectorWeight, Complex.ofReal_mul, Complex.ofReal_ofNat, smul_eq_mul, e]
    ring
  convert h using 1
  funext k
  rw [map_smul, hCoeff]
  change (heatConnectorWeight m τ k : ℂ) * (L (e k) * ⟪e k, B g⟫_ℂ) =
    ((heatConnectorWeight m τ k : ℂ) * ⟪e k, B g⟫_ℂ) * L (e k)
  ring

theorem heatConnectorWeight_summable {m τ : ℝ} (hτ : 0 < τ) :
    Summable (heatConnectorWeight m τ) := by
  let t := (16 * Real.pi ^ 2 * τ)⁻¹
  have ht : 0 < t := by dsimp [t]; positivity
  have hFin := periodHeat4_finite zero_lt_one ht (0 : Coordinates 4)
  change (∑' k : Grid 4, ENNReal.ofReal (euclideanHeat4 t (0 + gridPoint 1 k))) < ⊤ at hFin
  simp only [zero_add] at hFin
  have hSum : Summable (fun k : Grid 4 ↦ euclideanHeat4 t (gridPoint 1 k)) := by
    simpa only [ENNReal.toReal_ofReal (euclideanHeat4_nonneg _ _)] using ENNReal.summable_toReal hFin.ne
  let c := (4 * Real.pi * t) ^ 2
  have hC : c ≠ 0 := by dsimp [c]; positivity
  have hFormula (k : Grid 4) :
      heatConnectorWeight m τ k =
        (2 * τ * Real.exp (-(τ * m)) * c) * euclideanHeat4 t (gridPoint 1 k) := by
    have hFreq : periodicFrequency 1 k = (2 * Real.pi) • gridPoint 1 k := by
      funext i
      simp [periodicFrequency, gridPoint, Pi.smul_apply]
    rw [heatConnectorWeight, freeHeatSymbol, massiveFrequency, hFreq, squareSum_smul,
      show -τ * (m + (2 * Real.pi) ^ 2 * squareSum (gridPoint 1 k)) =
        -(τ * m) + -squareSum (gridPoint 1 k) / (4 * t) by
        dsimp [t]
        field_simp [Real.pi_ne_zero, hτ.ne']
        ring, Real.exp_add, euclideanHeat4]
    change 2 * τ * (Real.exp (-(τ * m)) * Real.exp _) = _ * (c⁻¹ * Real.exp _)
    rw [← mul_assoc, mul_assoc (2 * τ * Real.exp (-(τ * m))) c, ← mul_assoc c,
      mul_inv_cancel₀ hC, one_mul]
  rw [funext hFormula]
  exact hSum.mul_left (2 * τ * Real.exp (-(τ * m)) * c)

def heatConnectorMeasure (m τ : ℝ) : Measure (Grid 4) :=
  Measure.sum (fun k ↦ ENNReal.ofReal (heatConnectorWeight m τ k) • Measure.dirac k)

instance heatConnectorMeasure_isFinite {m τ : ℝ} [Fact (0 < τ)] :
    IsFiniteMeasure (heatConnectorMeasure m τ) where
  measure_univ_lt_top := by
    have hτ : 0 < τ := Fact.out
    rw [heatConnectorMeasure, Measure.sum_apply _ MeasurableSet.univ]
    simp only [Measure.smul_apply, Measure.dirac_apply_of_mem (Set.mem_univ _), smul_eq_mul, mul_one]
    rw [← ENNReal.ofReal_tsum_of_nonneg (heatConnectorWeight_nonneg hτ.le)
      (heatConnectorWeight_summable hτ)]
    exact ENNReal.ofReal_lt_top

theorem heatConnectorMeasure_integral {m τ : ℝ} (hτ : 0 < τ)
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {F : Grid 4 → E} (hF : Integrable F (heatConnectorMeasure m τ)) :
    (∫ k, F k ∂heatConnectorMeasure m τ) = ∑' k, heatConnectorWeight m τ k • F k := by
  rw [heatConnectorMeasure, integral_sum_measure hF]
  apply tsum_congr
  intro k
  rw [integral_smul_measure, integral_dirac,
    ENNReal.toReal_ofReal (heatConnectorWeight_nonneg hτ.le k)]

theorem integral_heatConnector {m r₀ : ℝ} (hr : 0 < r₀) (s : ℝ)
    (A B : UnitTorusOperator) (f g : UnitTorusL2) :
    (∫ k : Grid 4,
      (⟪f, A (torusOperatorFourierBasis 1 k)⟫_ℂ *
       ⟪torusOperatorFourierBasis 1 k, B g⟫_ℂ) ∂heatConnectorMeasure m (cutoffTime r₀ s)) =
      ⟪f, (A * cutoffHeatLog m hr s * B) g⟫_ℂ := by
  let e := torusOperatorFourierBasis 1
  let F (k : Grid 4) := ⟪f, A (e k)⟫_ℂ * ⟪e k, B g⟫_ℂ
  haveI : Fact (0 < cutoffTime r₀ s) := ⟨cutoffTime_pos hr s⟩
  have heUnit (k : Grid 4) : ‖e k‖ = 1 := e.orthonormal.norm_eq_one k
  have hF (k : Grid 4) : ‖F k‖ ≤ (‖f‖ * ‖A‖) * ‖B g‖ := by
    rw [show F k = _ by rfl, norm_mul]
    have h₁ := (norm_inner_le_norm (𝕜 := ℂ) f (A (e k))).trans
      (mul_le_mul_of_nonneg_left (A.le_opNorm (e k)) (norm_nonneg _))
    have h₂ := norm_inner_le_norm (𝕜 := ℂ) (e k) (B g)
    rw [heUnit, mul_one] at h₁
    rw [heUnit, one_mul] at h₂
    exact mul_le_mul h₁ h₂ (norm_nonneg _) (by positivity)
  have hmF : StronglyMeasurable F := (Measurable.of_discrete).stronglyMeasurable
  have hInt : Integrable F (heatConnectorMeasure m (cutoffTime r₀ s)) :=
    ⟨hmF.aestronglyMeasurable, hasFiniteIntegral_of_bounded (Filter.Eventually.of_forall hF)⟩
  change (∫ k, F k ∂heatConnectorMeasure m (cutoffTime r₀ s)) = _
  rw [heatConnectorMeasure_integral (cutoffTime_pos hr s) hInt]
  exact (hasSum_heatConnector hr s A B f g).tsum_eq

end FixedMass
