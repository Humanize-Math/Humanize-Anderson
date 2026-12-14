import PAM4D.Contraction
import PAM4D.CumulantHierarchy

/-!
# Weighted bounds for spatial Haar product connector sources
-/

open Function MeasureTheory
open scoped ENNReal Classical

noncomputable section
namespace PAM4D

/-- A deterministic connector factor pulls out of the entire split
cumulant, including its one-block and binary contributions. -/
theorem cumulantConnectorSource_smul_left {V R 𝕜 : Type*}
    [Fintype V] [CommRing R] [CommRing 𝕜] [Algebra 𝕜 R]
    (E : R →ₗ[𝕜] 𝕜) (hE : E 1 = 1) (Z : V → R) (i : V) (c : 𝕜) (x y : R) :
    cumulantConnectorSource E Z i (c • x) y = c * cumulantConnectorSource E Z i x y := by
  have h (a b : R) : finiteCumulantLinearSlot E Z i (a * b) = cumulantConnectorSource E Z i a b :=
    (finiteCumulantLinearSlot_apply E Z i _).trans (finiteCumulant_updated_mul E hE Z i a b)
  calc
    _ = finiteCumulantLinearSlot E Z i ((c • x) * y) := (h (c • x) y).symm
    _ = c * finiteCumulantLinearSlot E Z i (x * y) := by rw [smul_mul_assoc, map_smul, smul_eq_mul]
    _ = _ := congrArg (c * ·) (h x y)

/-- The exact split yields the three source bounds that enter the high
arity bootstrap, with both singleton placements counted. -/
theorem cumulantConnectorSource_norm_le {V R : Type*} [Fintype V] [Nontrivial V]
    [CommRing R] [Algebra ℂ R] (E : R →ₗ[ℂ] ℂ) (hE : E 1 = 1) (Z : V → R) (i : V) (x y : R) :
    ‖cumulantConnectorSource E Z i x y‖ ≤
      ‖twoRootCumulant E x y Z (hierarchyRemaining i)‖ +
      ‖E x‖ * ‖oneRootCumulant E y Z (hierarchyRemaining i)‖ +
      ‖oneRootCumulant E x Z (hierarchyRemaining i)‖ * ‖E y‖ +
      ∑ A ∈ ((hierarchyRemaining i).powerset.erase ∅).erase (hierarchyRemaining i),
        ‖oneRootCumulant E x Z A‖ * ‖oneRootCumulant E y Z (hierarchyRemaining i \ A)‖ := by
  rw [cumulantConnectorSource_singleton_split E hE]
  refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
  · refine (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl) |>.trans_eq ?_
    simp only [norm_mul]
  · exact (norm_sum_le _ _).trans_eq (Finset.sum_congr rfl fun _ _ ↦ norm_mul _ _)

variable {A B X Y : Type*} [MeasurableSpace A] [MeasurableSpace B] [MeasurableSpace X] [MeasurableSpace Y]

/-- The upward source as a product-measure integral admits the supremum
connector contraction bound. -/
theorem upward_weighted_product_integral (μA : Measure A) (μ : Measure X) (ν : Measure Y)
    [SFinite μ] [SFinite ν]
    (F : A → X → Y → ℂ) (K : X → Y → ℂ)
    (wOut : A → ℝ≥0∞) (wInput : A → X → Y → ℝ≥0∞)
    (hF : Measurable (fun z : A × X × Y ↦ F z.1 z.2.1 z.2.2))
    (hK : Measurable (uncurry K))
    (hwInput : Measurable (fun z : A × X × Y ↦ wInput z.1 z.2.1 z.2.2))
    (hw : ∀ a η ζ, wOut a ≤ wInput a η ζ) (bound : ℝ≥0∞) (hbound : ∀ η ζ, ‖K η ζ‖ₑ ≤ bound)
    (hI : ∀ a, Integrable (fun z : X × Y ↦ K z.1 z.2 * F a z.1 z.2) (μ.prod ν)) :
    (∫⁻ a, wOut a * ‖∫ z : X × Y, K z.1 z.2 * F a z.1 z.2 ∂(μ.prod ν)‖ₑ ∂μA) ≤
      bound * ∫⁻ a, ∫⁻ η, ∫⁻ ζ, wInput a η ζ * ‖F a η ζ‖ₑ ∂ν ∂μ ∂μA := by
  have hEq (a : A) :
      (∫ z : X × Y, K z.1 z.2 * F a z.1 z.2 ∂(μ.prod ν)) =
        upwardContraction μ ν F K a := integral_prod _ (hI a)
  simp_rw [hEq]
  exact upward_weighted_integral μA μ ν F K wOut wInput hF hK hwInput hw bound hbound

/-- The binary source as a product-measure integral admits the anchored
weighted row bound with no exterior volume factor. -/
theorem binary_weighted_product_integral_left (μA : Measure A) (μB : Measure B)
    (μ : Measure X) (ν : Measure Y) [SFinite μ] [SFinite ν] [SFinite μB]
    (F : A → X → ℂ) (K : X → Y → ℂ) (G : Y → B → ℂ)
    (wOut : A → B → ℝ≥0∞) (wF : A → X → ℝ≥0∞) (wK : X → Y → ℝ≥0∞) (wG : Y → B → ℝ≥0∞)
    (hF : Measurable (uncurry F)) (hK : Measurable (uncurry K)) (hG : Measurable (uncurry G))
    (hwF : Measurable (uncurry wF)) (hwK : Measurable (uncurry wK)) (hwG : Measurable (uncurry wG))
    (hweights : ∀ a b η ζ, wOut a b ≤ wF a η * wK η ζ * wG ζ b)
    (cK cG : ℝ≥0∞) (hKbound : ∀ η, (∫⁻ ζ, wK η ζ * ‖K η ζ‖ₑ ∂ν) ≤ cK)
    (hGbound : ∀ ζ, (∫⁻ b, wG ζ b * ‖G ζ b‖ₑ ∂μB) ≤ cG)
    (hI : ∀ a b, Integrable (fun z : X × Y ↦ F a z.1 * K z.1 z.2 * G z.2 b) (μ.prod ν)) :
    (∫⁻ a, ∫⁻ b, wOut a b *
      ‖∫ z : X × Y, F a z.1 * K z.1 z.2 * G z.2 b ∂(μ.prod ν)‖ₑ ∂μB ∂μA) ≤
      cK * cG * (∫⁻ a, ∫⁻ η, wF a η * ‖F a η‖ₑ ∂μ ∂μA) := by
  have hEq (a : A) (b : B) :
      (∫ z : X × Y, F a z.1 * K z.1 z.2 * G z.2 b ∂(μ.prod ν)) =
        binaryContraction μ ν F K G a b := integral_prod _ (hI a b)
  simp_rw [hEq]
  exact binary_weighted_integral_left μA μB μ ν F K G wOut wF wK wG hF hK hG
    hwF hwK hwG hweights cK cG hKbound hGbound

private theorem inverseRadiusSquares_mul {r : ℝ} (hr : 0 < r) :
    ENNReal.ofReal (r⁻¹ ^ 2) * ENNReal.ofReal (r ^ 2) = 1 := by
  rw [← ENNReal.ofReal_mul (sq_nonneg _), ← mul_pow, inv_mul_cancel₀ hr.ne', one_pow, ENNReal.ofReal_one]

/-- The scaled connector supremum multiplies the normalized input norm
one arity higher. This is the arity normalization of the upward bound. -/
theorem upward_weighted_arity_normalization {r : ℝ} (hr : 0 < r) (k : ℕ)
    {out inp K C : ℝ≥0∞}
    (hOut : out ≤ K * inp) (hK : ENNReal.ofReal (r ^ 2) * K ≤ C) :
    aritySpatialScale r k * out ≤ C * (aritySpatialScale r (k + 1) * inp) := by
  have hScale : aritySpatialScale r k * ENNReal.ofReal (r⁻¹ ^ 2) = aritySpatialScale r (k + 1) := by
    rw [inv_pow, ← Real.rpow_natCast, ← Real.rpow_neg hr.le]
    exact upward_arity_scale hr k
  calc
    _ ≤ aritySpatialScale r k * (K * inp) := mul_le_mul_left' hOut _
    _ = (aritySpatialScale r k * ENNReal.ofReal (r⁻¹ ^ 2)) *
        (ENNReal.ofReal (r ^ 2) * K) * inp := by
      calc
        _ = aritySpatialScale r k * ((ENNReal.ofReal (r⁻¹ ^ 2) * ENNReal.ofReal (r ^ 2)) * K) * inp := by
          rw [inverseRadiusSquares_mul hr, one_mul, mul_assoc]
        _ = _ := by ac_rfl
    _ ≤ _ := by
      rw [hScale]
      exact (mul_le_mul_right' (mul_le_mul_left' hK _) _).trans_eq (by ac_rfl)

/-- The scaled connector row bound multiplies the normalized daughter
norms at the actual binary daughter arities. -/
theorem binary_weighted_arity_normalization {r : ℝ} (hr : 0 < r) {k a b : ℕ} (hab : a + b = k + 1)
    {out left right K C : ℝ≥0∞}
    (hOut : out ≤ K * left * right) (hK : ENNReal.ofReal (r⁻¹ ^ 2) * K ≤ C) :
    aritySpatialScale r k * out ≤ C * (aritySpatialScale r a * left) * (aritySpatialScale r b * right) := by
  have hScale : aritySpatialScale r k * ENNReal.ofReal (r ^ 2) =
      aritySpatialScale r a * aritySpatialScale r b := by
    rw [← Real.rpow_natCast]
    exact binary_arity_scale hr hab
  have hRadius : ENNReal.ofReal (r ^ 2) * ENNReal.ofReal (r⁻¹ ^ 2) = 1 :=
    (mul_comm _ _).trans (inverseRadiusSquares_mul hr)
  calc
    _ ≤ aritySpatialScale r k * (K * left * right) := mul_le_mul_left' hOut _
    _ = (aritySpatialScale r k * ENNReal.ofReal (r ^ 2)) *
        (ENNReal.ofReal (r⁻¹ ^ 2) * K) * left * right := by
      rw [mul_assoc (aritySpatialScale r k) (ENNReal.ofReal (r ^ 2)), ← mul_assoc (ENNReal.ofReal (r ^ 2)),
        hRadius, one_mul]
      ac_rfl
    _ ≤ _ := by
      rw [hScale]
      exact (mul_le_mul_right' (mul_le_mul_right' (mul_le_mul_left' hK _) _) _).trans_eq (by ac_rfl)

end PAM4D
