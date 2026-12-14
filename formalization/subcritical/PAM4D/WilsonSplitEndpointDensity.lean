import PAM4D.PhysicalWilsonDeconvolvedHierarchy
import PAM4D.UVContinuousCoefficient
import PAM4D.ConnectorSourceNorm

/-!
# Exact physical Wilson split at heat-smoothed endpoints
-/

open Function MeasureTheory Finset Polynomial
open scoped BigOperators Classical ContinuousMap Polynomial

noncomputable section
namespace PAM4D

variable {L : ℝ} [Fact (0 < L)]
local notation "T" => PAMTorus L

local instance wilsonSplitHaarNegInvariant : (volume : Measure (PAMTorus L)).IsNegInvariant := by
  constructor
  rw [volume_pi]
  exact (measurePreserving_pi (fun _ : Fin 4 ↦ (volume : Measure (AddCircle L)))
    (fun _ : Fin 4 ↦ (volume : Measure (AddCircle L)))
    (fun _ ↦ Measure.measurePreserving_neg (volume : Measure (AddCircle L)))).map_eq

theorem compactTorusComplexHeat4_real_time (t : ℝ) (x : T) :
    compactTorusComplexHeat4 L (t : ℂ) x = (compactTorusHeat4 L t x : ℂ) :=
  periodComplexHeat4_ofReal L t (torusRepresentative4 L x)

def wilsonEndpointHeatProfile {t : ℝ} (ht : 0 < t) : C(T, ℂ) :=
  ⟨fun y ↦ compactTorusHeat4 L t y, Complex.continuous_ofReal.comp (uvCompactTorusHeat4_continuous ht)⟩

theorem wilsonEndpointHeatProfile_integrable {t : ℝ} (ht : 0 < t) :
    Integrable (wilsonEndpointHeatProfile (L := L) ht : T → ℂ) :=
  (wilsonEndpointHeatProfile ht).continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

theorem uvBoundedComplexHeatConvolution_real_time {t : ℝ} (ht : 0 < t) :
    uvBoundedComplexHeatConvolution L (t : ℂ) ht =
      uvBoundedConvolution volume (wilsonEndpointHeatProfile ht) (wilsonEndpointHeatProfile_integrable ht) := by
  ext f x
  change (∫ y : T, compactTorusComplexHeat4 L (t : ℂ) y * f (x - y)) =
    ∫ y : T, (compactTorusHeat4 L t y : ℂ) * f (x - y)
  simp only [compactTorusComplexHeat4_real_time]

/-- The sampled operator regarded as a genuine two-exterior-endpoint
density at the specified smoothing time and positive Green cutoff. -/
def wilsonSmoothedVertexEndpoint {u : ℂ} (hu : ‖u‖ = 1) (huRe : 0 < u.re)
    (m : ℂ) (G Q : ℂ[X]) (M n : ℕ) {t : ℝ} (ht : 0 < t) (s : ℝ)
    (A : C(T, ℂ)) (x y : T) : ℂ :=
  uvAngledTestedVertexPath L hu huRe m G Q M n (uvBoundedComplexHeatConvolution L (t : ℂ) ht)
    (uvArityRightHeatProfile4 ht y) x s A

set_option maxHeartbeats 600000 in
/-- The left daughter in the deconvolved split is the very same sampled
endpoint density, with its right exterior endpoint set to the attachment
point. This is a bilinear transpose of the actual retained operator. -/
theorem wilsonSmoothedVertexEndpoint_left_daughter {u : ℂ} (hu : ‖u‖ = 1) (huRe : 0 < u.re)
    (m : ℂ) (G Q : ℂ[X]) (M n : ℕ) {t : ℝ} (ht : 0 < t) (s : ℝ)
    (A : C(T, ℂ)) (x y : T) :
    uvBoundedComplexHeatConvolution L (t : ℂ) ht
      (uvReverseVertexCoefficient volume (angledHeatPath4_integrable L hu huRe m s)
        A 1 (uvAnchoredSmoothingProfile L (wilsonEndpointHeatProfile ht) x) G (-Q) M n) y =
      wilsonSmoothedVertexEndpoint hu huRe m G Q M n ht s A x y := by
  let l := uvAnchoredSmoothingProfile L (wilsonEndpointHeatProfile ht) x
  let f := uvArityRightHeatProfile4 ht y
  let K := angledHeatPath4 L u m s
  let hKI := angledHeatPath4_integrable L hu huRe m s
  let H := wilsonEndpointHeatProfile (L := L) ht
  let W := finiteVertex (M + 1) (uvBoundedPotential A G Q) (Polynomial.C (angledConvolutionPath4 L hu huRe m s))
  let V := finiteVertex (M + 1)
    (Polynomial.C (uvMultiplication A) * G.map (algebraMap ℂ (Module.End ℂ C(T, ℂ))) +
      (-Q).map (algebraMap ℂ (Module.End ℂ C(T, ℂ)))) (Polynomial.C (uvConvolution volume K hKI))
  let ρ : (C(T, ℂ) →L[ℂ] C(T, ℂ)) →+* Module.End ℂ C(T, ℂ) :=
    ContinuousLinearMap.toLinearMapRingHom
  have hPayload : W.map ρ = V := by
    have hPot : (uvBoundedPotential A G Q).map ρ =
        Polynomial.C (uvMultiplication A) * G.map (algebraMap ℂ (Module.End ℂ C(T, ℂ))) +
          (-Q).map (algebraMap ℂ (Module.End ℂ C(T, ℂ))) := uvBoundedPotential_map_toLinearMap A G Q
    unfold W V
    simp only [finiteVertex_eq_sum, Polynomial.map_sum, Polynomial.map_mul, Polynomial.map_pow,
      hPot, Polynomial.map_C]
    rfl
  have hV : V.coeff n = (W.coeff n).toLinearMap := by
    rw [← hPayload, Polynomial.coeff_map]
    rfl
  have hId : uvMultiplication (1 : C(T, ℂ)) = (1 : Module.End ℂ C(T, ℂ)) := by
    ext g z
    simp [uvMultiplication]
  have hPair := uvVertexCoefficient_bilinear_transpose volume (angledHeatPath4_measurable L hu huRe m s)
    hKI A 1 l f G (-Q) M n
  rw [hId, Polynomial.C_1, one_mul] at hPair
  change (∫ z, l z * (V.coeff n f) z) = ∫ z, uvReverseVertexCoefficient volume hKI A 1 l G (-Q) M n z * f z at hPair
  unfold wilsonSmoothedVertexEndpoint uvAngledTestedVertexPath
  rw [uvBoundedComplexHeatConvolution_real_time ht]
  change uvConvolution volume H (wilsonEndpointHeatProfile_integrable ht)
      (uvReverseVertexCoefficient volume hKI A 1 l G (-Q) M n) y =
    uvConvolution volume H (wilsonEndpointHeatProfile_integrable ht) (W.coeff n f) x
  rw [uvConvolution_kernel_form, uvConvolution_kernel_form]
  rw [hV] at hPair
  change (∫ z, f z * uvReverseVertexCoefficient volume hKI A 1 l G (-Q) M n z) =
    ∫ z, l z * ((W.coeff n).toLinearMap f) z
  rw [hPair]
  apply integral_congr_ae
  exact .of_forall fun z ↦ mul_comm _ _

theorem wilsonSmoothedVertexEndpoint_right_daughter {u : ℂ} (hu : ‖u‖ = 1) (huRe : 0 < u.re)
    (m : ℂ) (G Q : ℂ[X]) (M n : ℕ) {t : ℝ} (ht : 0 < t) (s : ℝ)
    (A : C(T, ℂ)) (x y : T) :
    uvBoundedComplexHeatConvolution L (t : ℂ) ht
      ((finiteVertex (M + 1) (uvBoundedPotential A G Q) (Polynomial.C (angledConvolutionPath4 L hu huRe m s))).coeff n
        (uvArityRightHeatProfile4 ht y)) x =
      wilsonSmoothedVertexEndpoint hu huRe m G Q M n ht s A x y := rfl

section RootedSources

variable {Ω V : Type*} [MeasurableSpace Ω] {P : Measure Ω} [Fintype V]

/-- Ordinary stochastic cumulant with the first attached vertex and its
prescribed exterior slot block. -/
def wilsonOneRootDensity (X : V → Ω → ℂ) (l : Ω → ℂ) (A : Finset V) : ℂ :=
  uvOrderedCumulant P (fun k : Option {j : V // j ∈ A} ↦ k.elim l (fun j ↦ X j.1))

/-- Ordinary stochastic cumulant with both attached vertices and the
remaining exterior slots. -/
def wilsonTwoRootDensity (X : V → Ω → ℂ) (l r : Ω → ℂ) (A : Finset V) : ℂ :=
  uvOrderedCumulant P (fun k : Option (Option {j : V // j ∈ A}) ↦
    k.elim l (fun j ↦ j.elim r (fun i ↦ X i.1)))

private theorem wilsonCumulant_outerRoot_smul {I : Type*} [Fintype I] (c : ℂ) (l : Ω → ℂ)
    (X : I → Ω → ℂ) :
    uvOrderedCumulant P (fun k : Option I ↦ k.elim (fun ω ↦ c * l ω) X) =
      c * uvOrderedCumulant P (fun k : Option I ↦ k.elim l X) := by
  let a (j : Option I) : ℂ := j.elim c (fun _ ↦ 1)
  let Y (j : Option I) := j.elim l X
  have hProd : (∏ j, a j) = c := by simp [a, Fintype.prod_option]
  have hZ : (fun k : Option I ↦ k.elim (fun ω ↦ c * l ω) X) =
      fun k ω ↦ a k * Y k ω := by
    funext j ω
    cases j <;> simp [a, Y]
  rw [hZ, uvOrderedCumulant_mul_slots, hProd]

/-- A deterministic connector factor leaves the actual covariance
or higher cumulant, and every binary term is the product of the two
actual rooted cumulants on its respective daughter slot blocks. -/
theorem momentEnvelopeConnectorSource_eq_wilsonDensities {B : Ω → ℝ} {hB : ∀ ω, 1 ≤ B ω}
    (hPow : ∀ n : ℕ, Integrable (fun ω ↦ B ω ^ n) P) (Z : V → momentEnvelopeAlgebra B hB)
    (i : V) (left right : momentEnvelopeAlgebra B hB) (c : ℂ)
    (X : V → Ω → ℂ) (l r : Ω → ℂ) (hX : ∀ v, (Z v).1 = X v)
    (hl : left.1 = fun ω ↦ c * l ω) (hr : right.1 = r) :
    cumulantConnectorSource (momentEnvelopeExpectation hPow) Z i left right =
      c * (wilsonTwoRootDensity (P := P) X l r (hierarchyRemaining i) +
        ∑ A ∈ (hierarchyRemaining i).powerset,
          wilsonOneRootDensity (P := P) X l A *
            wilsonOneRootDensity (P := P) X r (hierarchyRemaining i \ A)) := by
  have hL (A : Finset V) : oneRootCumulant (momentEnvelopeExpectation hPow) left Z A =
      c * wilsonOneRootDensity (P := P) X l A := by
    unfold oneRootCumulant wilsonOneRootDensity
    rw [momentEnvelopeExpectation_cumulant]
    have hF : (fun (j : Option {v : V // v ∈ A}) ω ↦ ((j.elim left (fun v ↦ Z v.1)).1) ω) =
        fun j ↦ j.elim (fun ω ↦ c * l ω) (fun v ↦ X v.1) := by
      funext j ω
      cases j <;> simp [hl, hX]
    rw [hF, wilsonCumulant_outerRoot_smul]
  have hR (A : Finset V) : oneRootCumulant (momentEnvelopeExpectation hPow) right Z A =
      wilsonOneRootDensity (P := P) X r A := by
    unfold oneRootCumulant wilsonOneRootDensity
    rw [momentEnvelopeExpectation_cumulant]
    congr 1
    funext j ω
    cases j <;> simp [hr, hX]
  have hT (A : Finset V) : twoRootCumulant (momentEnvelopeExpectation hPow) left right Z A =
      c * wilsonTwoRootDensity (P := P) X l r A := by
    unfold twoRootCumulant wilsonTwoRootDensity
    rw [momentEnvelopeExpectation_cumulant]
    have hF : (fun (j : Option (Option {v : V // v ∈ A})) ω ↦
        ((j.elim left (fun k ↦ k.elim right (fun v ↦ Z v.1))).1) ω) =
        fun j ↦ j.elim (fun ω ↦ c * l ω) (fun k ↦ k.elim r (fun v ↦ X v.1)) := by
      funext j ω
      rcases j with (_ | _ | j) <;> simp [hl, hr, hX]
    rw [hF, wilsonCumulant_outerRoot_smul]
  simp only [cumulantConnectorSource, hT, hL, hR, mul_add, Finset.mul_sum, mul_assoc]

end RootedSources

end PAM4D
