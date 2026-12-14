import PAM4D.TorusCompactGaussianInversion
import PAM4D.PhysicalGaussianPairing
import PAM4D.TaggedStochasticFourier

/-! Equality of the physical kernel weight and the Gaussian spectral weight. -/

open Function MeasureTheory Filter Set
open scoped Classical ENNReal InnerProductSpace ComplexConjugate BigOperators ContinuousMap

noncomputable section
namespace PAM4D

theorem torusCompactOperatorWeight_eq_realTime (L : ℝ) (σ : ℝ) (k l : Grid 4) :
    torusCompactOperatorWeight L (σ,(k,l)) = torusRealTimeH7Weight L (torusRealTimeCompactEquiv (σ,(k,l))) := by
  let d := 2*Real.pi/L
  let B := 1 + (∑ j, (gridPoint d k j)^2) + (∑ j, (gridPoint d l j)^2)
  have hB : 0 < B := by dsimp [B]; positivity
  have hBase : 1 + σ^2 + (∑ j : Fin 8, (gridPoint d (periodLiftOperatorGrid k l) j)^2) = B+σ^2 := by
    unfold B
    rw [Fin.sum_univ_add (a := 4) (b := 4)]
    simp only [gridPoint, periodLiftOperatorGrid, periodLiftEndpointJoin_castAdd,
      periodLiftEndpointJoin_natAdd, Pi.neg_apply, Int.cast_neg, mul_neg, neg_sq]
    ring
  simp only [torusRealTimeCompactEquiv_apply]
  change Real.sqrt ((B+σ^2)^(-7 : ℝ) / B^(-5 : ℝ)) * Real.sqrt (B^(-5 : ℝ)) =
    Real.sqrt ((1 + σ^2 + (∑ j : Fin 8, (gridPoint d (periodLiftOperatorGrid k l) j)^2))^(-7 : ℝ))
  rw [hBase, ← Real.sqrt_mul (div_nonneg (Real.rpow_nonneg (by positivity) _)
    (Real.rpow_nonneg hB.le _)), div_mul_cancel₀ _ (Real.rpow_pos_of_pos hB _).ne']

variable {L : ℝ} [Fact (0 < L)]
local notation "T" => PAMTorus L
local instance : Fact (1 ≤ (2 : ℝ≥0∞)) := ⟨by norm_num⟩

/-- Multiplication by the output Fourier character, as a map into the
noise Hilbert space. -/
def torusGaussianModeResponse (k l : Grid 4) : ℂ →L[ℝ] Lp ℂ 2 (volume : Measure T) :=
  let e : C(T,ℂ) := ⟨fun x => compactTorusCharacter L k x * compactTorusCharacter L (-l) x,
    (compactTorusCharacter_continuous L k).mul (compactTorusCharacter_continuous L (-l))⟩
  (ContinuousMap.toLp 2 (volume : Measure T) ℝ).comp
    (((ContinuousLinearMap.id ℂ ℂ).smulRight e).restrictScalars ℝ)

theorem torusGaussianModeResponse_coe (k l : Grid 4) (u : ℂ) :
    (⇑(torusGaussianModeResponse (L := L) k l u)) =ᵐ[(volume : Measure T)]
      fun x => u*(compactTorusCharacter L k x*compactTorusCharacter L (-l) x) := by
  unfold torusGaussianModeResponse
  exact ContinuousMap.coeFn_toLp (𝕜 := ℝ) _ _

def torusGaussianRealCoordinate (im : Bool) :
    Lp ℂ 2 (volume : Measure T) →L[ℝ] Lp ℝ 2 (volume : Measure T) :=
  (torusGaussianFourierProjection im).compLpL (p := 2) (μ := (volume : Measure T))

theorem torusGaussianRealCoordinate_coe (im : Bool) (x : Lp ℂ 2 (volume : Measure T)) :
    (⇑(torusGaussianRealCoordinate (L := L) im x)) =ᵐ[(volume : Measure T)]
      fun u => torusGaussianFourierProjection im (x u) :=
  (torusGaussianFourierProjection im).coeFn_compLp x

theorem torusGaussianModeResponse_real_pair (k l : Grid 4) (f u : ℂ) :
    f.re • torusGaussianRealCoordinate (L := L) false (torusGaussianModeResponse (L := L) k l u) +
      f.im • torusGaussianRealCoordinate (L := L) true (torusGaussianModeResponse (L := L) k l u) =
    torusGaussianRealCoordinate (L := L) false (torusGaussianModeResponse (L := L) k l (conj f*u)) := by
  apply Lp.ext
  filter_upwards [Lp.coeFn_add
      (f.re • torusGaussianRealCoordinate (L := L) false (torusGaussianModeResponse (L := L) k l u))
      (f.im • torusGaussianRealCoordinate (L := L) true (torusGaussianModeResponse (L := L) k l u)),
    Lp.coeFn_smul f.re (torusGaussianRealCoordinate (L := L) false (torusGaussianModeResponse (L := L) k l u)),
    Lp.coeFn_smul f.im (torusGaussianRealCoordinate (L := L) true (torusGaussianModeResponse (L := L) k l u)),
    torusGaussianRealCoordinate_coe false (torusGaussianModeResponse (L := L) k l u),
    torusGaussianRealCoordinate_coe true (torusGaussianModeResponse (L := L) k l u),
    torusGaussianRealCoordinate_coe false (torusGaussianModeResponse (L := L) k l (conj f*u)),
    torusGaussianModeResponse_coe (L := L) k l u,torusGaussianModeResponse_coe (L := L) k l (conj f*u)] with
      x h₀ h₁ h₂ h₃ h₄ h₅ h₆ h₇
  rw [h₀,Pi.add_apply,h₁,h₂,Pi.smul_apply,Pi.smul_apply,h₃,h₄,h₅,h₆,h₇]
  simp [torusGaussianFourierProjection,Complex.mul_re,Complex.mul_im,Complex.conj_re,Complex.conj_im,smul_eq_mul]
  ring

def torusAffineContourScalar (L β : ℝ) (a : ℝ → ℂ) (σ : ℝ) (k l : Grid 4) : ℂ :=
  (((2*Real.pi)⁻¹:ℝ):ℂ)*(β:ℂ)⁻¹^2*∫ τ, a (σ-τ) *
    torusFreeResolventSymbol L (parabolicAffineMass β τ) k *
    torusFreeResolventSymbol L (parabolicAffineMass β τ) (-l)

theorem torusGaussianFourierResponse_toLp_affine {β T₀ B : ℝ}
    (hβ : 0 < β) (hT : 0 ≤ T₀) (hB₀ : 0 ≤ B)
    {χ : ℝ → ℝ} (hχ : ContDiff ℝ 2 χ) (hχs : HasCompactSupport χ) (hχT : tsupport χ ⊆ Ioo 0 T₀)
    (hB : ∀ t, |χ t| ≤ B) (im : Bool) (σ : ℝ) (k l : Grid 4) :
    (torusRealTimeFourierResponse_memLp (L := L) hβ hT hB₀ hχ.continuous.measurable hB im
      (σ,periodLiftOperatorGrid k l)).toLp
      (testedTorusHeatResponse β T₀ (torusRealTimeFourierTest χ im (σ,periodLiftOperatorGrid k l))) =
    torusGaussianRealCoordinate (L := L) im (torusGaussianModeResponse (L := L) k l
      (torusAffineContourScalar L β (torusNumericalLaplaceCutoff (fun t => (χ t:ℂ))) σ k l)) := by
  apply Lp.ext
  filter_upwards [MemLp.coeFn_toLp (torusRealTimeFourierResponse_memLp (L := L) hβ hT hB₀
    hχ.continuous.measurable hB im (σ,periodLiftOperatorGrid k l)),torusGaussianRealCoordinate_coe im _,
    torusGaussianModeResponse_coe k l
      (torusAffineContourScalar L β (torusNumericalLaplaceCutoff (fun t => (χ t:ℂ))) σ k l)]
    with x h₁ h₂ h₃
  rw [h₁,h₂,h₃,torusGaussianFourierResponse_affine hβ hχ hχs hχT]
  apply congrArg (torusGaussianFourierProjection im)
  unfold torusAffineContourScalar
  ring

end PAM4D
