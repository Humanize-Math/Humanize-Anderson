import Critical.MaskProbe
import FixedMass.PhysicalCoarseTestPairing

/-! Gaussian translation representation and the square-root inequality for
the heat semigroup used by the physical tests. -/

noncomputable section
namespace Critical.Shield.Pulse
open PAM4D FixedMass MeasureTheory Filter
open scoped FixedMass ComplexConjugate InnerProductSpace ContDiff Topology
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 550000

/-- The probability law of the Euclidean heat increment at time one. -/
def heatLaw : Measure (Coordinates 4) :=
  volume.withDensity fun x => ENNReal.ofReal (euclideanHeat4 1 x)

instance : IsProbabilityMeasure heatLaw where
  measure_univ := by
    rw [heatLaw,withDensity_apply _ MeasurableSet.univ,Measure.restrict_univ,
      ← ofReal_integral_eq_lintegral_ofReal (euclideanHeat4_integrable zero_lt_one)
        (.of_forall (euclideanHeat4_nonneg 1)),euclideanHeat4_integral zero_lt_one,
      ENNReal.ofReal_one]

private theorem phase_average (c : ℝ) (k : Grid 4) :
    (∫ x, compactTorusCharacter 1 k (torusProjection4 1 (c • x)) ∂heatLaw) =
      torusHeatSymbol 1 (c^2) k := by
  have hm : Measurable (fun x => ENNReal.ofReal (euclideanHeat4 1 x)) :=
    ENNReal.continuous_ofReal.measurable.comp (euclideanHeat4_measurable 1)
  have he (x : Coordinates 4) : spatialCharacter (periodicFrequency 1 k) (c • x) =
      spatialCharacter (c • periodicFrequency 1 k) x := by
    simp only [spatialCharacter,Pi.smul_apply,smul_eq_mul,mul_left_comm _ c,mul_assoc]
  have hi := euclideanHeat4_fourierMultiplier zero_lt_one (c • periodicFrequency 1 k)
  rw [squareSum_smul,one_mul] at hi
  rw [heatLaw,integral_withDensity_eq_integral_toReal_smul hm
    (.of_forall fun _ => ENNReal.ofReal_lt_top),torusHeatSymbol,← hi]
  apply integral_congr_ae
  filter_upwards with x
  rw [ENNReal.toReal_ofReal (euclideanHeat4_nonneg _ _),Complex.real_smul,
    compactTorusCharacter_projection,he]

private theorem phase_translate (z : UnitTorus) (f : UnitTorusL2) (k : Grid 4) :
    (torusOperatorFourierBasis 1).repr (torusTranslationIsometry z f) k =
      compactTorusCharacter 1 k z * (torusOperatorFourierBasis 1).repr f k := by
  let T := torusTranslationIsometry z
  have h := T.inner_map_map (torusOperatorMode 1 k) f
  unfold T at h
  rw [torusTranslationIsometry_mode,inner_smul_left] at h
  have hnorm : ‖compactTorusCharacter 1 k z‖ = 1 := spatialCharacter_norm _ _
  have hu : compactTorusCharacter 1 k z * conj (compactTorusCharacter 1 k z) = 1 := by
    rw [Complex.mul_conj,Complex.normSq_eq_norm_sq,hnorm]
    simp
  simp only [HilbertBasis.repr_apply_apply,torusOperatorFourierBasis_apply]
  rw [← h,← mul_assoc,hu,one_mul]

theorem integrable_of_constant_norm {F : Type*} [NormedAddCommGroup F] {f : Coordinates 4 → F}
    (hc : Continuous f) {B : ℝ} (hb : ∀ x, ‖f x‖ = B) : Integrable f heatLaw :=
  (integrable_const B).mono' hc.aestronglyMeasurable (.of_forall fun x => (hb x).le)

theorem heat_average (c : ℝ) (f : UnitTorusL2) :
    (∫ x, torusTranslationIsometry (torusProjection4 1 (c • x)) f ∂heatLaw) =
      torusFourierHeat (c^2) (sq_nonneg _) f := by
  have hp : Continuous (torusProjection4 1) :=
    continuous_pi fun i => (AddCircle.continuous_mk' 1).comp (continuous_apply i)
  have hi : Integrable
      (fun x : Coordinates 4 => torusTranslationIsometry (torusProjection4 1 (c • x)) f)
      heatLaw := integrable_of_constant_norm
        ((continuous_unitTorusTranslation f).comp (hp.comp (continuous_const.smul continuous_id)))
        (B := ‖f‖) fun x => LinearIsometryEquiv.norm_map _ _
  apply (torusOperatorFourierBasis 1).repr.injective
  ext k
  rw [torusFourierHeat_repr,← phase_average,
    show (torusOperatorFourierBasis 1).repr
      (∫ x, torusTranslationIsometry (torusProjection4 1 (c • x)) f ∂heatLaw) k =
        ∫ x, (torusOperatorFourierBasis 1).repr
          (torusTranslationIsometry (torusProjection4 1 (c • x)) f) k ∂heatLaw by
          simp only [HilbertBasis.repr_apply_apply,integral_inner hi]]
  simp_rw [phase_translate,integral_mul_const]

theorem heat_double {t : ℝ} (ht : 0 ≤ t) (f : UnitTorusL2) :
    ‖torusFourierHeat t ht f‖^2 ≤
      ‖f‖ * ‖torusFourierHeat (t+t) (add_nonneg ht ht) f‖ := by
  have h := norm_inner_le_norm (𝕜 := ℂ) f (torusFourierHeat (t+t) (add_nonneg ht ht) f)
  rw [← torusFourierHeat_unit_add_apply ht ht,← torusFourierHeat_inner_symmetric ht,
    inner_self_eq_norm_sq_to_K,norm_pow,RCLike.norm_ofReal,abs_of_nonneg (norm_nonneg _),
    torusFourierHeat_unit_add_apply ht ht] at h
  exact h

end Critical.Shield.Pulse
