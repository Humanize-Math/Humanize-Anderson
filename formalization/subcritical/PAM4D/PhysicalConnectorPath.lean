import PAM4D.PhysicalConnector
import PAM4D.PhysicalVertexPath

/-!
# Exact split source for the derivative of the angled physical vertex
-/

open Finset MeasureTheory Polynomial
open scoped BigOperators Polynomial ContinuousMap

noncomputable section
namespace PAM4D

variable (L : ℝ) [Fact (0 < L)] {u : ℂ} (hu : ‖u‖ = 1) (huRe : 0 < u.re) (m : ℂ)

local instance volumeNegInvariant : (volume : Measure (PAMTorus L)).IsNegInvariant := by
  constructor
  rw [volume_pi]
  exact (measurePreserving_pi (fun _ : Fin 4 ↦ (volume : Measure (AddCircle L)))
    (fun _ : Fin 4 ↦ (volume : Measure (AddCircle L)))
    (fun _ ↦ Measure.measurePreserving_neg (volume : Measure (AddCircle L)))).map_eq

/-- Left exterior smoothing profile at a fixed physical output point. -/
def uvAnchoredSmoothingProfile (J : C(PAMTorus L, ℂ)) (x : PAMTorus L) : C(PAMTorus L, ℂ) :=
  ⟨fun z ↦ J (x - z), J.continuous.comp (continuous_const.sub continuous_id)⟩

set_option maxHeartbeats 600000 in
/-- Exact degree-by-degree split of the smoothed physical vertex source.
The antidiagonal accounts for every retained distribution of the degree
between the two daughters. -/
theorem angledSmoothedVertexCoefficient_hasDerivAt_split {M n : ℕ} (hn : n < M + 1)
    (A : C(PAMTorus L, ℂ)) {G Q : ℂ[X]} (hG : VanishesBelow 1 G) (hQ : VanishesBelow 2 Q)
    (J f : C(PAMTorus L, ℂ)) (hJI : Integrable (J : PAMTorus L → ℂ)) (x : PAMTorus L)
    {s : ℝ} (hs : 0 < s) :
    let V (t : ℝ) := finiteVertex (M + 1) (uvBoundedPotential A G Q)
      (C (angledConvolutionPath4 L hu huRe m t))
    HasDerivAt (fun t ↦ uvBoundedConvolution volume J hJI ((V t).coeff n f) x)
      (∑ ij ∈ antidiagonal n, ∫ z : PAMTorus L × PAMTorus L,
        uvReverseVertexCoefficient volume (angledHeatPath4_integrable L hu huRe m s)
          A 1 (uvAnchoredSmoothingProfile L J x) G (-Q) M ij.1 z.1 *
          angledHeatPathIntegrand4 L u m s (z.1 - z.2) * ((V s).coeff ij.2 f) z.2
          ∂(volume.prod volume)) s := by
  intro V
  have hD := angledSmoothedVertexCoefficient_hasDerivAt L hu huRe m hn A hG hQ
    (uvBoundedConvolution volume J hJI) f x hs
  let K := angledHeatPath4 L u m s
  let H := angledHeatPathIntegrand4 L u m s
  have hK := angledHeatPath4_measurable L hu huRe m s
  have hLine : Measurable (fun z : PAMTorus L ↦ (s, z)) := measurable_const.prodMk measurable_id
  have hH := (angledHeatPathIntegrand4_joint_measurable L hu huRe m).comp hLine
  let hKI := angledHeatPath4_integrable L hu huRe m s
  let hHI := angledHeatPathIntegrand4_integrable L hu huRe m s
  let Cν : C(PAMTorus L, ℂ) →L[ℂ] C(PAMTorus L, ℂ) := angledConvolutionConnector4 L hu huRe m s
  let ρ : (C(PAMTorus L, ℂ) →L[ℂ] C(PAMTorus L, ℂ)) →+*
      Module.End ℂ C(PAMTorus L, ℂ) := ContinuousLinearMap.toLinearMapRingHom
  let VL := finiteVertex (M + 1)
    (C (uvMultiplication A) * G.map (algebraMap ℂ (Module.End ℂ C(PAMTorus L, ℂ))) +
      (-Q).map (algebraMap ℂ (Module.End ℂ C(PAMTorus L, ℂ))))
    (C (uvConvolution volume K hKI))
  have hV : (V s).map ρ = VL := by
    calc
      _ = finiteVertex (M + 1) ((uvBoundedPotential A G Q).map ρ)
          ((C (angledConvolutionPath4 L hu huRe m s)).map ρ) := by
        change (finiteVertex (M + 1) (uvBoundedPotential A G Q)
          (C (angledConvolutionPath4 L hu huRe m s))).map ρ = _
        simp only [finiteVertex_eq_sum, Polynomial.map_sum, Polynomial.map_mul, Polynomial.map_pow]
      _ = _ := by
        rw [Polynomial.map_C, uvBoundedPotential_map_toLinearMap]
        rfl
  have hVcoeff (j : ℕ) : VL.coeff j = ((V s).coeff j).toLinearMap := by
    rw [← hV, coeff_map]
    rfl
  have hC : ρ Cν = uvConvolution volume H hHI := rfl
  have hQuadratic :
      ((V s * C Cν * V s).coeff n).toLinearMap =
        (VL * C (uvConvolution volume H hHI) * VL).coeff n := by
    change ρ _ = _
    rw [← coeff_map, Polynomial.map_mul, Polynomial.map_mul, Polynomial.map_C, hV, hC]
  have hId : uvMultiplication (1 : C(PAMTorus L, ℂ)) =
      (1 : Module.End ℂ C(PAMTorus L, ℂ)) := by ext g y; simp [uvMultiplication]
  let l := uvAnchoredSmoothingProfile L J x
  have hSplit :=
    uvFiniteVertexCoefficient_connector_eq_integral volume hH hHI hK hKI A 1 l f G (-Q) M n
  rw [hId, Polynomial.C_1, one_mul] at hSplit
  have hSplit' :
      (∫ z, l z * ((VL * C (uvConvolution volume H hHI) * VL).coeff n f) z) =
        ∑ ij ∈ antidiagonal n, ∫ z : PAMTorus L × PAMTorus L,
          uvReverseVertexCoefficient volume hKI A 1 l G (-Q) M ij.1 z.1 *
            H (z.1 - z.2) * (VL.coeff ij.2 f) z.2 ∂(volume.prod volume) := hSplit
  have hEval :
      uvBoundedConvolution volume J hJI ((V s * C Cν * V s).coeff n f) x =
      ∫ z, l z * ((VL * C (uvConvolution volume H hHI) * VL).coeff n f) z := by
    change (uvConvolution volume J hJI (((V s * C Cν * V s).coeff n).toLinearMap f)) x = _
    rw [uvConvolution_kernel_form, hQuadratic]
    rfl
  apply hD.congr_deriv
  refine (hEval.trans hSplit').trans (Finset.sum_congr rfl fun ij _ ↦ ?_)
  apply integral_congr_ae
  refine .of_forall fun z ↦ ?_
  dsimp only
  rw [hVcoeff]
  rfl

end PAM4D
