import PAM4D.TaggedStochasticCoefficients
import PAM4D.EndpointFourier

/-!
# Fourier test of the actual retained two-slot path
-/

open Filter Function MeasureTheory Polynomial
open scoped BigOperators Classical ContinuousMap Polynomial Topology

noncomputable section

namespace PAM4D

variable (L : ℝ) [Fact (0 < L)]

/-- Torus Fourier characters have continuous representatives on the
physical compact torus, even though their defining fundamental section
need only be measurable. -/
theorem compactTorusCharacter_continuous (k : Grid 4) : Continuous (compactTorusCharacter L k) := by
  have ho : IsOpenMap (torusProjection4 L) := by
    let f (_ : Fin 4) (x : ℝ) : AddCircle L := x
    change IsOpenMap (Pi.map f)
    refine IsOpenMap.piMap (fun i => ?_) (.of_forall fun i y => ?_)
    · exact QuotientAddGroup.isOpenMap_coe
    · exact ⟨torusRepresentative4 L (fun _ => y) i,
        congrFun (torusProjection4_representative L (fun _ => y)) i⟩
  have hc : Continuous (torusProjection4 L) :=
    continuous_pi fun i => QuotientAddGroup.continuous_mk.comp (continuous_apply i)
  have hs : Surjective (torusProjection4 L) := fun x => ⟨torusRepresentative4 L x, torusProjection4_representative L x⟩
  apply (ho.isQuotientMap hc hs).continuous_iff.mpr
  have h : compactTorusCharacter L k ∘ torusProjection4 L = spatialCharacter (periodicFrequency L k) :=
    funext (compactTorusCharacter_projection L k)
  rw [h]
  unfold spatialCharacter
  fun_prop

/-- Use the genuine torus character as an operator test function. -/
def taggedStochasticCharacter4 (k : Grid 4) : C(PAMTorus L, ℂ) :=
  ⟨compactTorusCharacter L k, compactTorusCharacter_continuous L k⟩

theorem taggedStochasticCharacter4_integrable (k : Grid 4) : Integrable (taggedStochasticCharacter4 L k : PAMTorus L → ℂ) :=
  memLp_one_iff_integrable.mp (MemLp.of_bound (compactTorusCharacter_measurable L k).aestronglyMeasurable
    1 (.of_forall fun x => (compactTorusCharacter_norm L k x).le))

theorem taggedStochasticCharacter4_reflection (k : Grid 4) (x : PAMTorus L) :
    taggedStochasticCharacter4 L (-k) (-x) = taggedStochasticCharacter4 L k x := by
  have h := torusProjection4_sub L 0 (torusRepresentative4 L x)
  rw [zero_sub, torusProjection4_representative] at h
  have hZero : torusProjection4 L 0 = 0 := by ext j; simp [torusProjection4]
  rw [hZero, zero_sub] at h
  change compactTorusCharacter L (-k) (-x) = compactTorusCharacter L k x
  have hMode : periodicFrequency L (-k) = -periodicFrequency L k := by
    funext j
    simp [periodicFrequency, gridPoint]
  calc
    _ = spatialCharacter (periodicFrequency L (-k)) (-torusRepresentative4 L x) := by
      rw [← h, compactTorusCharacter_projection]
    _ = spatialCharacter (periodicFrequency L k) (torusRepresentative4 L x) := by
      simp [hMode, spatialCharacter]
    _ = _ := by rw [← compactTorusCharacter_projection L k, torusProjection4_representative]

/-- The exterior convolution at zero is exactly the left Fourier test
of the physical operator output, with unnormalized Haar measure. -/
theorem taggedStochasticCharacter4_convolution_at_zero (k : Grid 4) (f : C(PAMTorus L, ℂ)) :
    uvBoundedConvolution volume (taggedStochasticCharacter4 L (-k))
        (taggedStochasticCharacter4_integrable L (-k)) f 0 =
      ∫ y, taggedStochasticCharacter4 L k y * f y := by
  let g (y : PAMTorus L) := taggedStochasticCharacter4 L (-k) y * f (-y)
  have hNeg : MeasurePreserving (MeasurableEquiv.neg (PAMTorus L)) volume volume := by
    rw [volume_pi]
    exact measurePreserving_pi (fun _ : Fin 4 => (volume : Measure (AddCircle L)))
      (fun _ : Fin 4 => (volume : Measure (AddCircle L)))
      (fun _ => Measure.measurePreserving_neg (volume : Measure (AddCircle L)))
  change (∫ y, taggedStochasticCharacter4 L (-k) y * f (0 - y)) = _
  simp only [zero_sub]
  change (∫ y, g y) = _
  rw [← hNeg.integral_comp' g]
  apply integral_congr_ae
  exact .of_forall fun y => by
    change taggedStochasticCharacter4 L (-k) (-y) * f (- -y) = _
    rw [taggedStochasticCharacter4_reflection, neg_neg]

@[simp] theorem taggedStochasticCharacter4_zero (x : PAMTorus L) :
    taggedStochasticCharacter4 L 0 x = 1 := by
  change spatialCharacter (periodicFrequency L 0) (torusRepresentative4 L x) = 1
  simp [spatialCharacter, periodicFrequency, gridPoint]

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {u : ℂ}

/-- Actual unnormalized Fourier covariance of the two distinct tagged
slots, evaluated against the character on each left endpoint and its
opposite character on each right endpoint. -/
def taggedPhysicalCovarianceFourier4 (hu : ‖u‖ = 1) (huRe : 0 < u.re)
    (m : Fin 2 → ℂ) (G Q : Fin 2 → ℂ[X]) (M : ℕ) (k : Fin 2 → Grid 4)
    (A : Ω → C(PAMTorus L, ℂ)) (s : ℝ) : TaggedL1Algebra M :=
  taggedPhysicalStochasticPath4 (P := P) L hu huRe id m G Q M
    (fun i => taggedStochasticCharacter4 L (-k i)) (fun i => taggedStochasticCharacter4 L (-k i))
    (fun i => taggedStochasticCharacter4_integrable L (-k i)) (fun _ => 0) A s

/-- The retained physical Fourier covariance extracts the actual pair
of degree-one operator coefficients, before any scalar asymptotics. -/
theorem taggedPhysicalCovarianceFourier4_twoTagCoefficient (hu : ‖u‖ = 1) (huRe : 0 < u.re)
    (m : Fin 2 → ℂ) (G Q : Fin 2 → ℂ[X]) {M : ℕ} (hM : 2 ≤ M) (k : Fin 2 → Grid 4)
    (A : Ω → C(PAMTorus L, ℂ)) (s : ℝ) :
    let d : ↥(covarianceDegrees M) := ⟨(1,1), mem_covarianceDegrees.mpr (by simpa using hM)⟩
    let n : Fin 2 → Fin (M + 1) := fun _ => ⟨1,by omega⟩
    taggedL1CoefficientCLM M d (taggedPhysicalCovarianceFourier4 (P := P) L hu huRe m G Q M k A s) =
      taggedPhysicalStochasticSlot4 (P := P) L hu huRe m G Q M n
        (fun i => taggedStochasticCharacter4 L (-k i)) (fun i => taggedStochasticCharacter4 L (-k i))
        (fun i => taggedStochasticCharacter4_integrable L (-k i)) (fun _ => 0) A s :=
  taggedPhysicalStochasticPath4_twoTagCoefficient (P := P) L hu huRe m G Q hM _ _ _ _ A s

end PAM4D
