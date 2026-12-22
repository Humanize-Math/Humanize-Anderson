import PAM4D.AngledDaughterSmoothing

/-!
# Exact connector transfer with arbitrary positive exterior smoothing time
-/

open Function MeasureTheory
open scoped ContinuousMap

noncomputable section
namespace PAM4D

theorem uvSectorConnector_daughter_smoothing (L : ℝ) [Fact (0 < L)]
    {s b : ℝ} (hs : 0 < s) (hb : 0 < b) {u m : ℂ}
    (l r : C(PAMTorus L,ℂ)) :
    let θ := u*(s:ℂ) - 2*(b:ℂ)
    0 < θ.re →
    (∫ z : PAMTorus L × PAMTorus L, l z.1 * angledHeatPathIntegrand4 L u m s (z.1-z.2) * r z.2
      ∂(volume.prod volume)) =
    ∫ z : PAMTorus L × PAMTorus L,
      uvBoundedComplexHeatConvolution L (b:ℂ) hb l z.1 *
        (u * Complex.exp (-(m*u)*(s:ℂ)) * compactTorusComplexHeat4 L θ (z.1-z.2)) *
        uvBoundedComplexHeatConvolution L (b:ℂ) hb r z.2 ∂(volume.prod volume) := by
  intro θ hθ
  letI : (volume : Measure (PAMTorus L)).IsNegInvariant := by
    constructor
    rw [volume_pi]
    exact (measurePreserving_pi (fun _ : Fin 4 ↦ (volume : Measure (AddCircle L)))
      (fun _ : Fin 4 ↦ (volume : Measure (AddCircle L)))
      (fun _ ↦ Measure.measurePreserving_neg (volume : Measure (AddCircle L)))).map_eq
  let c := u * Complex.exp (-(m*u)*(s:ℂ))
  let p := compactTorusComplexHeat4 L (θ+2*(b:ℂ))
  have hp : 0 < (θ+2*(b:ℂ)).re := by
    simp only [Complex.add_re,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,mul_zero,
      sub_zero,Complex.re_ofNat,Complex.im_ofNat]
    positivity
  have hTime : θ+2*(b:ℂ) = u*(s:ℂ) := by dsimp only [θ]; ring
  have hAmplitude (z : PAMTorus L) : angledHeatPathIntegrand4 L u m s z = c * p z := by
    simp only [c,p,hTime,angledHeatPathIntegrand4,angledTorusHeat4,if_pos hs,mul_assoc]
  have hPair := uvComplexHeatConvolution_daughter_smoothing L hθ hb l r
  calc
    _ = c * (∫ z : PAMTorus L × PAMTorus L, l z.1 * p (z.1-z.2) * r z.2 ∂(volume.prod volume)) := by
      rw [← integral_const_mul]
      apply integral_congr_ae
      exact .of_forall fun z ↦ by simp only [hAmplitude]; ring
    _ = c * (∫ z, l z * uvComplexHeatConvolution L (θ+2*(b:ℂ)) hp r z) :=
      congrArg (c * ·) (uvEndpointConnector_eq_integral volume (compactTorusComplexHeat4_measurable L hp)
        (compactTorusComplexHeat4_integrable L _ hp) l r).symm
    _ = c * (∫ z : PAMTorus L × PAMTorus L, uvComplexHeatConvolution L (b:ℂ) hb l z.1 *
        compactTorusComplexHeat4 L θ (z.1-z.2) * uvComplexHeatConvolution L (b:ℂ) hb r z.2
        ∂(volume.prod volume)) := congrArg (c * ·) hPair
    _ = _ := by
      rw [← integral_const_mul]
      apply integral_congr_ae
      exact .of_forall fun z ↦ by
        simp only [c,uvBoundedComplexHeatConvolution,uvComplexHeatConvolution,uvBoundedConvolution,
          LinearMap.mkContinuous_apply]
        ring

end PAM4D
