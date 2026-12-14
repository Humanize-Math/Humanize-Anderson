import PAM4D.UVOrderedPathIntegral

/-!
# Spatial split of the physical vertex

The left chain is integrated against its exterior profile, using the
bilinear transpose of each convolution. The two split endpoints are then
joined by the actual connector kernel on the Haar product measure.
-/

open Finset MeasureTheory Polynomial
open scoped BigOperators Polynomial ContinuousMap

noncomputable section
namespace PAM4D

variable {X : Type*} [TopologicalSpace X] [SecondCountableTopology X] [FirstCountableTopology X]
  [CompactSpace X] [AddCommGroup X] [IsTopologicalAddGroup X] [MeasurableSpace X] [BorelSpace X]
  (μ : Measure X) [IsFiniteMeasure μ] [μ.IsAddLeftInvariant] [μ.IsNegInvariant]

omit [FirstCountableTopology X] in
/-- Integrability of the genuine two-endpoint connector with bounded
continuous daughter profiles. -/
theorem uvEndpointConnector_integrable {H : X → ℂ} (hH : Measurable H) (hHI : Integrable H μ)
    (l r : C(X, ℂ)) :
    Integrable (fun z : X × X ↦ l z.1 * H (z.1 - z.2) * r z.2) (μ.prod μ) := by
  have hBase : Integrable (fun z : X × X ↦ H (z.1 - z.2)) (μ.prod μ) := by
    apply (integrable_prod_iff (hH.comp (measurable_fst.sub measurable_snd)).aestronglyMeasurable).2
    refine ⟨.of_forall (fun η ↦ hHI.comp_sub_left η), ?_⟩
    have hMass (η : X) : (∫ ζ, ‖H (η - ζ)‖ ∂μ) = ∫ ζ, ‖H ζ‖ ∂μ :=
      integral_sub_left_eq_self (fun ζ ↦ ‖H ζ‖) μ η
    change Integrable (fun η : X ↦ ∫ ζ, ‖H (η - ζ)‖ ∂μ) μ
    simp_rw [hMass]
    exact integrable_const _
  have hM : Measurable (fun z : X × X ↦ l z.1 * H (z.1 - z.2) * r z.2) :=
    ((l.continuous.measurable.comp measurable_fst).mul
      (hH.comp (measurable_fst.sub measurable_snd))).mul
      (r.continuous.measurable.comp measurable_snd)
  refine (hBase.norm.mul_const (‖l‖ * ‖r‖)).mono' hM.aestronglyMeasurable (.of_forall fun z ↦ ?_)
  rw [norm_mul, norm_mul, mul_comm ‖l z.1‖, mul_assoc]
  exact mul_le_mul_of_nonneg_left
    (mul_le_mul (l.norm_coe_le_norm _) (r.norm_coe_le_norm _) (norm_nonneg _) (norm_nonneg _))
    (norm_nonneg _)

/-- Opening an actual convolution gives the product of the left profile,
the connector at the difference of the two endpoints, and the right profile. -/
theorem uvEndpointConnector_eq_integral {H : X → ℂ} (hH : Measurable H) (hHI : Integrable H μ)
    (l r : C(X, ℂ)) :
    (∫ η, l η * uvConvolution μ H hHI r η ∂μ) =
      ∫ z : X × X, l z.1 * H (z.1 - z.2) * r z.2 ∂μ.prod μ := by
  rw [integral_prod _ (uvEndpointConnector_integrable μ hH hHI l r)]
  apply integral_congr_ae
  refine .of_forall fun η ↦ ?_
  dsimp only
  rw [uvConvolution_kernel_form, ← integral_const_mul]
  simp_rw [mul_assoc]

/-- Transpose of convolution for the bilinear pairing \(\int l r\).
Reflection is sufficient, including for complex angled propagators. -/
theorem uvConvolution_bilinear_transpose {K : X → ℂ} (hK : Measurable K) (hKI : Integrable K μ)
    (l r : C(X, ℂ)) :
    (∫ η, l η * uvConvolution μ K hKI r η ∂μ) =
      ∫ ζ, uvConvolution μ (fun z ↦ K (-z)) hKI.comp_neg l ζ * r ζ ∂μ := by
  have hI := uvEndpointConnector_integrable μ hK hKI l r
  rw [uvEndpointConnector_eq_integral μ hK hKI, integral_prod _ hI, integral_integral_swap hI]
  apply integral_congr_ae
  refine .of_forall fun ζ ↦ ?_
  dsimp only
  rw [uvConvolution_kernel_form, ← integral_mul_const]
  apply integral_congr_ae
  exact .of_forall fun η ↦ by
    dsimp only
    rw [neg_sub, mul_comm (l η)]

/-- Apply a potential chain backwards to its left exterior profile. Each
edge is reflected because the left endpoint is now the integration variable. -/
def uvReversePathProfile {K : X → ℂ} (hKI : Integrable K μ) (A B : C(X, ℂ)) :
    (j : ℕ) → (Fin (j + 1) → Bool) → C(X, ℂ) → C(X, ℂ)
  | 0, w, l => (if w 0 then B else A) * l
  | j + 1, w, l => uvReversePathProfile hKI A B j (Fin.tail w)
      (uvConvolution μ (fun z ↦ K (-z)) hKI.comp_neg ((if w 0 then B else A) * l))

theorem uvPathProfile_bilinear_transpose {K : X → ℂ} (hK : Measurable K) (hKI : Integrable K μ)
    (A B : C(X, ℂ)) (j : ℕ) (w : Fin (j + 1) → Bool) (l r : C(X, ℂ)) :
    (∫ z, l z * uvPathProfile μ K hKI A B r j w z ∂μ) =
      ∫ z, uvReversePathProfile μ hKI A B j w l z * r z ∂μ := by
  induction j generalizing l with
  | zero =>
    simp only [uvPathProfile, uvReversePathProfile, ContinuousMap.mul_apply]
    apply integral_congr_ae
    exact .of_forall fun z ↦ by ring
  | succ j ih =>
    let g : C(X, ℂ) := if w 0 then B else A
    let r' := uvPathProfile μ K hKI A B r j (Fin.tail w)
    calc
      _ = ∫ z, (g * l : C(X, ℂ)) z * uvConvolution μ K hKI r' z ∂μ := by
        apply integral_congr_ae
        exact .of_forall fun z ↦ by simp only [uvPathProfile, g, r', ContinuousMap.mul_apply]; ring
      _ = ∫ z, uvConvolution μ (fun q ↦ K (-q)) hKI.comp_neg (g * l) z * r' z ∂μ :=
        uvConvolution_bilinear_transpose μ hK hKI (g * l) r'
      _ = _ := ih (Fin.tail w) (uvConvolution μ (fun q ↦ K (-q)) hKI.comp_neg (g * l))

/-- A pair of actual ordered words factors through the two split endpoints. -/
theorem uvOrderedWords_connector_eq_integral {H K : X → ℂ}
    (hH : Measurable H) (hHI : Integrable H μ) (hK : Measurable K) (hKI : Integrable K μ)
    (A B l r : C(X, ℂ)) (j k : ℕ) (w : Fin (j + 1) → Bool) (v : Fin (k + 1) → Bool) :
    (∫ z, l z * uvPathProfile μ K hKI A B
      (uvConvolution μ H hHI (uvPathProfile μ K hKI A B r k v)) j w z ∂μ) =
      ∫ z : X × X, uvReversePathProfile μ hKI A B j w l z.1 *
        H (z.1 - z.2) * uvPathProfile μ K hKI A B r k v z.2 ∂μ.prod μ := by
  rw [uvPathProfile_bilinear_transpose μ hK]
  exact uvEndpointConnector_eq_integral μ hH hHI _ _

omit [SecondCountableTopology X] [FirstCountableTopology X] [AddCommGroup X]
  [IsTopologicalAddGroup X] [μ.IsAddLeftInvariant] [μ.IsNegInvariant] in
private theorem continuousPair_integrable (l r : C(X, ℂ)) :
    Integrable (fun z ↦ l z * r z) μ :=
  (l.continuous.mul r.continuous).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

private def uvHaarPairing (l : C(X, ℂ)) : C(X, ℂ) →ₗ[ℂ] ℂ where
  toFun r := ∫ z, l z * r z ∂μ
  map_add' r q := by
    change (∫ z, l z * (r z + q z) ∂μ) = _
    simp only [mul_add]
    exact integral_add (continuousPair_integrable μ l r) (continuousPair_integrable μ l q)
  map_smul' c r := by
    change (∫ z, l z * (c * r z) ∂μ) = c * ∫ z, l z * r z ∂μ
    simp only [mul_left_comm (l _), integral_const_mul]

/-- Trace the left daughter of a vertex coefficient back from the
exterior profile to its connector endpoint. -/
def uvReverseVertexCoefficient {K : X → ℂ} (hKI : Integrable K μ)
    (A B l : C(X, ℂ)) (G Q : ℂ[X]) (M n : ℕ) : C(X, ℂ) :=
  ∑ j ∈ range (M + 1), ∑ w : Fin (j + 1) → Bool,
    (G ^ (uvGaussianPositions w).card * Q ^ uvBareVertexCount j w).coeff n •
      uvReversePathProfile μ hKI A B j w l

theorem uvVertexCoefficient_bilinear_transpose {K : X → ℂ} (hK : Measurable K) (hKI : Integrable K μ)
    (A B l r : C(X, ℂ)) (G Q : ℂ[X]) (M n : ℕ) :
    let V := finiteVertex (M + 1)
      (C (uvMultiplication A) * G.map (algebraMap ℂ (Module.End ℂ C(X, ℂ))) +
        C (uvMultiplication B) * Q.map (algebraMap ℂ (Module.End ℂ C(X, ℂ))))
      (C (uvConvolution μ K hKI))
    (∫ z, l z * (V.coeff n r) z ∂μ) =
      ∫ z, uvReverseVertexCoefficient μ hKI A B l G Q M n z * r z ∂μ := by
  intro V
  change uvHaarPairing μ l (V.coeff n r) = _
  have hCoeff := uvFiniteVertex_polynomial_coeff (uvMultiplication A) (uvMultiplication B)
    (uvConvolution μ K hKI) G Q n M
  change V.coeff n = _ at hCoeff
  rw [hCoeff]
  calc
    _ = uvHaarPairing μ r (uvReverseVertexCoefficient μ hKI A B l G Q M n) := by
      simp only [uvReverseVertexCoefficient, LinearMap.sum_apply, map_sum, LinearMap.smul_apply,
        map_smul, uvPotentialWord_apply_path]
      apply Finset.sum_congr rfl
      intro j _
      apply Finset.sum_congr rfl
      intro w _
      congr 1
      change (∫ z, l z * uvPathProfile μ K hKI A B r j w z ∂μ) =
        ∫ z, r z * uvReversePathProfile μ hKI A B j w l z ∂μ
      rw [uvPathProfile_bilinear_transpose μ hK]
      apply integral_congr_ae
      exact .of_forall fun z ↦ mul_comm _ _
    _ = _ := integral_congr_ae (.of_forall fun z ↦ mul_comm _ _)

/-- The retained coefficient of the physical quadratic vertex factors
into the actual daughter profiles at the two Haar connector endpoints. -/
theorem uvFiniteVertexCoefficient_connector_eq_integral {H K : X → ℂ}
    (hH : Measurable H) (hHI : Integrable H μ) (hK : Measurable K) (hKI : Integrable K μ)
    (A B l r : C(X, ℂ)) (G Q : ℂ[X]) (M n : ℕ) :
    let V := finiteVertex (M + 1)
      (C (uvMultiplication A) * G.map (algebraMap ℂ (Module.End ℂ C(X, ℂ))) +
        C (uvMultiplication B) * Q.map (algebraMap ℂ (Module.End ℂ C(X, ℂ))))
      (C (uvConvolution μ K hKI))
    (∫ z, l z * ((V * C (uvConvolution μ H hHI) * V).coeff n r) z ∂μ) =
      ∑ ij ∈ antidiagonal n, ∫ z : X × X,
        uvReverseVertexCoefficient μ hKI A B l G Q M ij.1 z.1 *
          H (z.1 - z.2) * (V.coeff ij.2 r) z.2 ∂μ.prod μ := by
  intro V
  change uvHaarPairing μ l ((V * C (uvConvolution μ H hHI) * V).coeff n r) = _
  rw [Polynomial.coeff_mul]
  simp only [Polynomial.coeff_mul_C, LinearMap.sum_apply, map_sum, Module.End.mul_apply]
  refine Finset.sum_congr rfl fun ij _ ↦ ?_
  change (∫ z, l z * (V.coeff ij.1 (uvConvolution μ H hHI (V.coeff ij.2 r))) z ∂μ) = _
  rw [uvVertexCoefficient_bilinear_transpose μ hK hKI A B l _ G Q M ij.1]
  exact uvEndpointConnector_eq_integral μ hH hHI _ _

end PAM4D
