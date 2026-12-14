import PAM4D.AngledWilsonConnectorNorm
import PAM4D.PhysicalConnector
import PAM4D.PhysicalPropagatorPath

/-!
# Transfer of connector smoothing to the two attached profiles
-/

open Function MeasureTheory
open scoped ContinuousMap ENNReal

noncomputable section
namespace PAM4D

variable (L : ℝ) [Fact (0 < L)]

local instance daughterSmoothingVolumeNegInvariant : (volume : Measure (PAMTorus L)).IsNegInvariant := by
  constructor
  rw [volume_pi]
  exact (measurePreserving_pi (fun _ : Fin 4 ↦ (volume : Measure (AddCircle L)))
    (fun _ : Fin 4 ↦ (volume : Measure (AddCircle L)))
    (fun _ ↦ Measure.measurePreserving_neg (volume : Measure (AddCircle L)))).map_eq

private theorem compactComplexHeat_bounded {a : ℂ} (ha : 0 < a.re) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ x : PAMTorus L, ‖compactTorusComplexHeat4 L a x‖ ≤ B := by
  have ha₀ : a ≠ 0 := fun h ↦ ha.ne' (congrArg Complex.re h)
  let κ := a.re / ‖a‖
  have hκ : 0 < κ := div_pos ha (norm_pos_iff.mpr ha₀)
  have hSector : κ * ‖a‖ ≤ a.re := by dsimp [κ]; rw [div_mul_cancel₀ _ (norm_ne_zero_iff.mpr ha₀)]
  obtain ⟨C, _, hC, _, hProfile⟩ := compactTorusComplexConnector_profile_bounds 0 hκ
  obtain ⟨hSup, _⟩ := hProfile L (r := 1) zero_lt_one ha₀ hSector 1
  let B := κ⁻¹ ^ 2 * (C * ((‖a‖ / κ)⁻¹ ^ 2 + L⁻¹ ^ 4))
  have hB : 0 ≤ B := by dsimp [B]; positivity
  refine ⟨B, hB, fun x ↦ ?_⟩
  have h := hSup x
  simp only [one_mul, norm_one, ← ofReal_norm_eq_enorm] at h
  exact (ENNReal.ofReal_le_ofReal_iff hB).mp h

theorem compactTorusComplexHeat4_integrable (a : ℂ) (ha : 0 < a.re) :
    Integrable (compactTorusComplexHeat4 L a) := by
  obtain ⟨B, _, hB⟩ := compactComplexHeat_bounded L ha
  exact (integrable_const B).mono' (compactTorusComplexHeat4_measurable L ha).aestronglyMeasurable
    (.of_forall hB)

/-- The compact complex semigroup realized on continuous test profiles. -/
def uvComplexHeatConvolution (a : ℂ) (ha : 0 < a.re) : Module.End ℂ C(PAMTorus L, ℂ) :=
  uvConvolution volume (compactTorusComplexHeat4 L a) (compactTorusComplexHeat4_integrable L a ha)

theorem uvComplexHeatConvolution_semigroup {a b : ℂ}
    (ha : 0 < a.re) (hb : 0 < b.re) (f : C(PAMTorus L, ℂ)) :
    uvComplexHeatConvolution L a ha (uvComplexHeatConvolution L b hb f) =
      uvComplexHeatConvolution L (a + b) (by rw [Complex.add_re]; positivity) f := by
  ext x
  let p := compactTorusComplexHeat4 L a
  let q := compactTorusComplexHeat4 L b
  let r := compactTorusComplexHeat4 L (a + b)
  let F (z : PAMTorus L × PAMTorus L) := p (x - z.1) * q (z.1 - z.2) * f z.2
  have hp := compactTorusComplexHeat4_measurable L ha
  have hq := compactTorusComplexHeat4_measurable L hb
  obtain ⟨C, hC, hpb⟩ := compactComplexHeat_bounded L ha
  obtain ⟨D, hD, hqb⟩ := compactComplexHeat_bounded L hb
  have hF : Measurable F :=
    ((hp.comp (measurable_const.sub measurable_fst)).mul (hq.comp (measurable_fst.sub measurable_snd))).mul
      (f.continuous.measurable.comp measurable_snd)
  have hFI : Integrable F (volume.prod volume) := by
    refine (integrable_const (C * D * ‖f‖)).mono' hF.aestronglyMeasurable (.of_forall fun z ↦ ?_)
    change ‖p (x - z.1) * q (z.1 - z.2) * f z.2‖ ≤ C * D * ‖f‖
    rw [norm_mul, norm_mul]
    exact mul_le_mul (mul_le_mul (hpb _) (hqb _) (norm_nonneg _) hC)
      (f.norm_coe_le_norm _) (norm_nonneg _) (mul_nonneg hC hD)
  let hpI := compactTorusComplexHeat4_integrable L a ha
  let hqI := compactTorusComplexHeat4_integrable L b hb
  let hrI := compactTorusComplexHeat4_integrable L (a+b) (by rw [Complex.add_re]; positivity)
  change uvConvolution volume p hpI (uvConvolution volume q hqI f) x = uvConvolution volume r hrI f x
  rw [uvConvolution_kernel_form _ p, uvConvolution_kernel_form _ r]
  calc
    _ = ∫ η, ∫ ζ, F (η, ζ) := by
      apply integral_congr_ae
      refine .of_forall fun η ↦ ?_
      dsimp only [F]
      rw [uvConvolution_kernel_form _ q, ← integral_const_mul]
      simp only [mul_assoc]
    _ = ∫ ζ, ∫ η, F (η, ζ) := integral_integral_swap hFI
    _ = _ := by
      apply integral_congr_ae
      refine .of_forall fun ζ ↦ ?_
      dsimp only [F]
      rw [integral_mul_const]
      exact congrArg (· * f ζ) (compactTorusComplexHeat4_semigroup L ha hb x ζ)

/-- Moving the two real heat factors from the connector onto the attached
profiles gives exactly the same Haar pairing. -/
theorem uvComplexHeatConvolution_daughter_smoothing {θ : ℂ} (hθ : 0 < θ.re)
    {t : ℝ} (ht : 0 < t) (l r : C(PAMTorus L, ℂ)) :
    (∫ z, l z * uvComplexHeatConvolution L (θ + 2 * (t : ℂ))
      (by simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero,
        sub_zero, Complex.re_ofNat, Complex.im_ofNat]; positivity) r z) =
    ∫ z : PAMTorus L × PAMTorus L,
      uvComplexHeatConvolution L (t : ℂ) ht l z.1 * compactTorusComplexHeat4 L θ (z.1 - z.2) *
        uvComplexHeatConvolution L (t : ℂ) ht r z.2 ∂(volume.prod volume) := by
  have hθt : 0 < (θ + (t : ℂ)).re := by rw [Complex.add_re]; exact add_pos hθ ht
  have hts : ((t : ℂ) + (θ + (t : ℂ))) = θ + 2 * (t : ℂ) := by ring
  have hComp :
      uvComplexHeatConvolution L (t : ℂ) ht
        (uvComplexHeatConvolution L θ hθ (uvComplexHeatConvolution L (t : ℂ) ht r)) =
      uvComplexHeatConvolution L (θ + 2 * (t : ℂ)) (by
        rw [← hts, Complex.add_re]; exact add_pos ht hθt) r := by
    have h₁ := uvComplexHeatConvolution_semigroup L hθ (show 0 < (t : ℂ).re from ht) r
    have h₂ := uvComplexHeatConvolution_semigroup L (show 0 < (t : ℂ).re from ht) hθt r
    rw [h₁, h₂]
    congr
  rw [← hComp]
  let p := compactTorusComplexHeat4 L (t : ℂ)
  let hpI := compactTorusComplexHeat4_integrable L (t : ℂ) ht
  let R := uvComplexHeatConvolution L (t : ℂ) ht r
  have hNeg (z : PAMTorus L) : p (-z) = p z := compactTorusComplexHeat4_neg L _ z
  have hTranspose := uvConvolution_bilinear_transpose volume (compactTorusComplexHeat4_measurable L ht) hpI
    l (uvComplexHeatConvolution L θ hθ R)
  have hAdjoint : uvConvolution volume (fun z ↦ p (-z)) hpI.comp_neg l = uvConvolution volume p hpI l := by
    ext z
    change (∫ η, p (-η) * l (z - η)) = ∫ η, p η * l (z - η)
    simp only [hNeg]
  change (∫ z, l z * uvConvolution volume p hpI (uvComplexHeatConvolution L θ hθ R) z) = _
  rw [hTranspose, hAdjoint]
  exact uvEndpointConnector_eq_integral volume (compactTorusComplexHeat4_measurable L hθ)
    (compactTorusComplexHeat4_integrable L θ hθ) _ _

/-- The original physical Wilson connector pairing equals the
deconvolved connector paired against its two smoothed daughters. -/
theorem uvAngledWilsonConnector_daughter_smoothing {ρ γ δ s : ℝ} (hs : 0 < s) {u m : ℂ}
    (hδ : 0 < δ) (l r : C(PAMTorus L, ℂ)) :
    let R := wilsonRadius ρ γ s
    let θ := u * (s : ℂ) - (2 * δ * R ^ 2 : ℝ)
    let t := δ * R ^ 2
    ∀ hR : 0 < R, 0 < θ.re →
    (∫ z : PAMTorus L × PAMTorus L, l z.1 *
      (wilsonClockJacobian ρ γ s • angledHeatPathIntegrand4 L u m s (z.1 - z.2)) * r z.2 ∂(volume.prod volume)) =
    ∫ z : PAMTorus L × PAMTorus L,
      uvComplexHeatConvolution L (t : ℂ) (show 0 < t by positivity) l z.1 *
        compactTorusAngledWilsonConnector L ρ γ δ s u m (z.1 - z.2) *
        uvComplexHeatConvolution L (t : ℂ) (show 0 < t by positivity) r z.2 ∂(volume.prod volume) := by
  intro R θ t hR hθ
  have ht : 0 < t := by positivity
  let a := u * wilsonAmplitude ρ γ s (m * u)
  let p := compactTorusComplexHeat4 L (θ + 2 * (t : ℂ))
  have hp : 0 < (θ + 2 * (t : ℂ)).re := by
    simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero,
      sub_zero, Complex.re_ofNat, Complex.im_ofNat]
    positivity
  have hTime : θ + 2 * (t : ℂ) = u * (s : ℂ) := by dsimp only [θ, t]; push_cast; ring
  have hAmplitude (z : PAMTorus L) :
      wilsonClockJacobian ρ γ s • angledHeatPathIntegrand4 L u m s z = a * p z := by
    simp only [a, p, hTime, angledHeatPathIntegrand4, angledTorusHeat4, if_pos hs, wilsonAmplitude,
      Complex.real_smul]
    ring
  have hPair := uvComplexHeatConvolution_daughter_smoothing L hθ ht l r
  calc
    _ = a * (∫ z : PAMTorus L × PAMTorus L, l z.1 * p (z.1 - z.2) * r z.2 ∂(volume.prod volume)) := by
      rw [← integral_const_mul]
      apply integral_congr_ae
      exact .of_forall fun z ↦ by simp only [hAmplitude]; ring
    _ = a * (∫ z, l z * uvComplexHeatConvolution L (θ + 2 * (t : ℂ)) hp r z) :=
      congrArg (a * ·) (uvEndpointConnector_eq_integral volume (compactTorusComplexHeat4_measurable L hp)
        (compactTorusComplexHeat4_integrable L _ hp) l r).symm
    _ = a * (∫ z : PAMTorus L × PAMTorus L, uvComplexHeatConvolution L (t : ℂ) ht l z.1 *
        compactTorusComplexHeat4 L θ (z.1 - z.2) * uvComplexHeatConvolution L (t : ℂ) ht r z.2
        ∂(volume.prod volume)) := congrArg (a * ·) hPair
    _ = _ := by
      rw [← integral_const_mul]
      apply integral_congr_ae
      exact .of_forall fun z ↦ by simp only [compactTorusAngledWilsonConnector, a, θ]; ring

/-- Bounded version of the same heat convolution for use in stochastic
daughter profiles. -/
def uvBoundedComplexHeatConvolution (a : ℂ) (ha : 0 < a.re) : C(PAMTorus L, ℂ) →L[ℂ] C(PAMTorus L, ℂ) :=
  uvBoundedConvolution volume (compactTorusComplexHeat4 L a) (compactTorusComplexHeat4_integrable L a ha)

/-- The heat-time physical connector pairing, without the Wilson
Jacobian, has the same exact transfer to the daughter profiles. -/
theorem uvAngledConnector_daughter_smoothing {ρ γ δ s : ℝ} (hγ : 0 < γ) (hs : 0 < s) {u m : ℂ}
    (hδ : 0 < δ) (l r : C(PAMTorus L, ℂ)) :
    let R := wilsonRadius ρ γ s
    let θ := u * (s : ℂ) - (2 * δ * R ^ 2 : ℝ)
    let t := δ * R ^ 2
    ∀ hR : 0 < R, 0 < θ.re →
    (∫ z : PAMTorus L × PAMTorus L, l z.1 * angledHeatPathIntegrand4 L u m s (z.1 - z.2) * r z.2
      ∂(volume.prod volume)) =
    ∫ z : PAMTorus L × PAMTorus L,
      uvBoundedComplexHeatConvolution L (t : ℂ) (show 0 < t by positivity) l z.1 *
        (u * Complex.exp (-(m * u) * (s : ℂ)) * compactTorusComplexHeat4 L θ (z.1 - z.2)) *
        uvBoundedComplexHeatConvolution L (t : ℂ) (show 0 < t by positivity) r z.2 ∂(volume.prod volume) := by
  intro R θ t hR hθ
  have ht : 0 < t := by positivity
  let j : ℂ := (wilsonClockJacobian ρ γ s : ℂ)
  have hj : 0 < wilsonClockJacobian ρ γ s := by unfold wilsonClockJacobian; split <;> positivity
  have hj₀ : j ≠ 0 := by
    change ((wilsonClockJacobian ρ γ s : ℝ) : ℂ) ≠ 0
    exact_mod_cast hj.ne'
  apply mul_left_cancel₀ hj₀
  have hPair := uvAngledWilsonConnector_daughter_smoothing L hs (u := u) (m := m) hδ l r hR hθ
  calc
    _ = ∫ z : PAMTorus L × PAMTorus L, l z.1 *
          (wilsonClockJacobian ρ γ s • angledHeatPathIntegrand4 L u m s (z.1 - z.2)) * r z.2
          ∂(volume.prod volume) := by
      rw [← integral_const_mul]
      apply integral_congr_ae
      exact .of_forall fun z ↦ by simp only [j, Complex.real_smul]; ring
    _ = _ := hPair.trans (by
      rw [← integral_const_mul]
      apply integral_congr_ae
      refine .of_forall fun z ↦ ?_
      change uvComplexHeatConvolution L (t : ℂ) ht l z.1 *
        (u * wilsonAmplitude ρ γ s (m * u) * compactTorusComplexHeat4 L θ (z.1 - z.2)) *
        uvComplexHeatConvolution L (t : ℂ) ht r z.2 =
        j * (uvComplexHeatConvolution L (t : ℂ) ht l z.1 *
          (u * Complex.exp (-(m * u) * (s : ℂ)) * compactTorusComplexHeat4 L θ (z.1 - z.2)) *
          uvComplexHeatConvolution L (t : ℂ) ht r z.2)
      simp only [j, wilsonAmplitude]
      ring)

end PAM4D
