import PAM4D.TaggedAnchoredAttachments
import PAM4D.AngledConnectorNorm
import PAM4D.UVContinuousCoefficient
import PAM4D.WilsonSplitEndpointDensity

/-!
# Moving the internal heat off both diagonal covariance daughters
-/

open Function MeasureTheory
open scoped BigOperators

noncomputable section

namespace PAM4D

variable {L : ℝ} [Fact (0 < L)]

def taggedSlotHeatFactors4 (t : ℝ) (x : Fin 3 → PAMTorus L) (a : PAMTorus L) : ℂ :=
  ∏ j, (compactTorusHeat4 L t (x j - a) : ℂ)

theorem taggedSlotHeatFactors4_continuous {t : ℝ} (ht : 0 < t) (x : Fin 3 → PAMTorus L) :
    Continuous (taggedSlotHeatFactors4 t x) :=
  continuous_finset_prod _ fun _ _ => Complex.continuous_ofReal.comp
    ((uvCompactTorusHeat4_continuous ht).comp (continuous_const.sub continuous_id))

/-- Heat smoothing the full covariance diagonal, with one endpoint at
the internal port and the other three exterior endpoints fixed. -/
def taggedDiagonalDaughter4 (t : ℝ) (x : Fin 3 → PAMTorus L) (η : PAMTorus L) : ℂ :=
  (compactDiagonalProfile4 L t (fun j => x j - η) : ℂ)

theorem taggedDiagonalDaughter4_eq_heat_integral (t : ℝ) (x : Fin 3 → PAMTorus L) (η : PAMTorus L) :
    taggedDiagonalDaughter4 t x η =
      ∫ a, (compactTorusHeat4 L t (η - a) : ℂ) * taggedSlotHeatFactors4 t x a := by
  let y : Fin 4 → PAMTorus L := Fin.cons η x
  have hMap : Measurable (fun a (_ : Fin 4) => a : PAMTorus L → Fin 4 → PAMTorus L) :=
    measurable_pi_lambda _ fun _ => measurable_id
  have hp := compactTorusHeat4_measurable L t
  have hMeas : Measurable (fun q : Fin 4 → PAMTorus L => ∏ j, (compactTorusHeat4 L t (y j - q j) : ℂ)) :=
    Finset.measurable_prod _ fun j _ => Complex.continuous_ofReal.measurable.comp <|
      hp.comp (measurable_const.sub (measurable_pi_apply j))
  have h := (compactEndpointMeasureSmoothing4_fullDiagonal L t y).symm
  change taggedDiagonalDaughter4 t x η = _ at h
  rw [compactEndpointMeasureSmoothing4, compactFullDiagonal4] at h
  simp only [mul_one] at h
  rw [integral_map hMap.aemeasurable hMeas.aestronglyMeasurable] at h
  simp only [Fin.prod_univ_succ, Function.comp_apply, y, Fin.cons_zero, Fin.cons_succ] at h
  exact h

/-- The complete binary source of two smoothed diagonal daughters equals
the complete bare diagonal attachment smoothed only in the six exterior
endpoints. The physical connector restores its original heat width. -/
theorem taggedDiagonalDaughters4_move_smoothing {t θ : ℝ} (ht : 0 < t) (hθ : 0 < θ)
    (c : ℂ) (x y : Fin 3 → PAMTorus L) :
    (∫ z : PAMTorus L × PAMTorus L,
      c * (compactTorusHeat4 L θ (z.1 - z.2) : ℂ) *
        (taggedDiagonalDaughter4 t x z.1 * taggedDiagonalDaughter4 t y z.2) ∂(volume.prod volume)) =
      ∫ z : PAMTorus L × PAMTorus L,
        c * (compactTorusHeat4 L (θ + 2 * t) (z.1 - z.2) : ℂ) *
          (taggedSlotHeatFactors4 t x z.1 * taggedSlotHeatFactors4 t y z.2) ∂(volume.prod volume) := by
  let X : Type := PAMTorus L
  let μ : Measure X := volume
  let S (a b : X) := (compactTorusHeat4 L t (a - b) : ℂ)
  let K (a b : X) := c * (compactTorusHeat4 L θ (a - b) : ℂ)
  let Kfull (a b : X) := c * (compactTorusHeat4 L (θ + 2 * t) (a - b) : ℂ)
  let F (a b : X) := taggedSlotHeatFactors4 t x a * taggedSlotHeatFactors4 t y b
  have hSymm (a b : X) : S a b = S b a := by
    dsimp [S]
    rw [← neg_sub b a, compactTorusHeat4_even]
  have hConnector (a b : X) :
      kernelSmoothing (μ.prod μ) (pairSmoothingKernel S) (uncurry K) (a,b) = Kfull a b := by
    have h := compactComplexConnector_pair_smoothing L ht (θ := (θ : ℂ)) (by simpa using hθ) c a b
    have he : (θ : ℂ) + 2 * (t : ℂ) = ((θ + 2 * t : ℝ) : ℂ) := by push_cast; ring
    rw [he] at h
    change (∫ z : X × X, S a z.1 * S b z.2 * K z.1 z.2 ∂(μ.prod μ)) = Kfull a b
    simpa only [μ, S, K, Kfull, compactTorusComplexHeat4_real_time] using h
  have hS {f g : (X × X) × (X × X) → X} (hf : Continuous f) (hg : Continuous g) :
      Continuous (fun z => S (f z) (g z)) :=
    Complex.continuous_ofReal.comp ((uvCompactTorusHeat4_continuous ht).comp (hf.sub hg))
  have hK : Continuous (fun z : (X × X) × (X × X) => K z.1.1 z.1.2) :=
    continuous_const.mul (Complex.continuous_ofReal.comp ((uvCompactTorusHeat4_continuous hθ).comp
      ((continuous_fst.comp continuous_fst).sub (continuous_snd.comp continuous_fst))))
  have hF : Continuous (fun z : (X × X) × (X × X) => F z.2.1 z.2.2) :=
    ((taggedSlotHeatFactors4_continuous ht x).comp (continuous_fst.comp continuous_snd)).mul
      ((taggedSlotHeatFactors4_continuous ht y).comp (continuous_snd.comp continuous_snd))
  have hAll : Continuous (fun z : (X × X) × (X × X) =>
      K z.1.1 z.1.2 * pairSmoothingKernel S z.1 z.2 * F z.2.1 z.2.2) :=
    (hK.mul ((hS (continuous_fst.comp continuous_fst) (continuous_fst.comp continuous_snd)).mul
      (hS (continuous_snd.comp continuous_fst) (continuous_snd.comp continuous_snd)))).mul hF
  letI : OpensMeasurableSpace (X × X) := inferInstanceAs (OpensMeasurableSpace (PAMTorus L × PAMTorus L))
  letI : SecondCountableTopology (X × X) := inferInstanceAs (SecondCountableTopology (PAMTorus L × PAMTorus L))
  have hInt := hAll.integrable_of_hasCompactSupport (μ := (μ.prod μ).prod (μ.prod μ))
    (HasCompactSupport.of_compactSpace _)
  have hSmoothing (z : X × X) : kernelSmoothing (μ.prod μ) (pairSmoothingKernel S) (uncurry F) z =
      taggedDiagonalDaughter4 t x z.1 * taggedDiagonalDaughter4 t y z.2 := by
    rw [taggedDiagonalDaughter4_eq_heat_integral, taggedDiagonalDaughter4_eq_heat_integral]
    change (∫ a : X × X, S z.1 a.1 * S z.2 a.2 * (taggedSlotHeatFactors4 t x a.1 *
      taggedSlotHeatFactors4 t y a.2) ∂(μ.prod μ)) = _
    rw [← integral_prod_mul]
    exact integral_congr_ae (.of_forall fun _ => by ring)
  have h := internal_endpoint_smoothing μ S K Kfull F hSymm hConnector hInt
  simp only [hSmoothing, μ, K, Kfull, F] at h
  exact h

end PAM4D
