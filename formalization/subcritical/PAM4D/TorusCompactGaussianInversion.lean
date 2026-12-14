import PAM4D.TorusGaussianMassTest
import PAM4D.TorusNumericalLocalization
import PAM4D.TorusCompactSpectralProbe

/-! Identification of a compact H⁻⁷ Gaussian Fourier coordinate with the affine-mass contour response. -/

open Function MeasureTheory Filter Set
open scoped Classical ENNReal FourierTransform ComplexConjugate BigOperators

noncomputable section
namespace PAM4D

variable {L : ℝ} [Fact (0 < L)]
local notation "T" => PAMTorus L

theorem angularFourier_time_modulation (f : ℝ → ℂ) (σ τ : ℝ) :
    angularFourier (fun t => Complex.exp ((-(σ*t):ℝ)*Complex.I)*f t) τ = angularFourier f (σ+τ) := by
  simp only [angularFourier_integral]
  apply integral_congr_ae
  refine .of_forall fun t => ?_
  change Complex.exp ((-(τ*t):ℝ)*Complex.I)*(Complex.exp ((-(σ*t):ℝ)*Complex.I)*f t) =
    Complex.exp ((-((σ+τ)*t):ℝ)*Complex.I)*f t
  rw [← mul_assoc,← Complex.exp_add]
  congr 2
  push_cast
  ring

def torusGaussianFourierProjection (im : Bool) : ℂ →L[ℝ] ℝ :=
  if im then Complex.imCLM else Complex.reCLM

theorem torusHeatModeResponse_affineMass_of_compactSupport {β T₀ : ℝ} (hβ : 0 < β) {φ : ℝ → ℂ}
    (hφT : ∀ t, t ∉ Ioo 0 T₀ → φ t = 0) (hφ : ContDiff ℝ 2 φ) (hφs : HasCompactSupport φ)
    (k l : Grid 4) (x : T) :
    torusHeatModeResponse β T₀ φ k l x =
      (compactTorusCharacter L k x * compactTorusCharacter L l x) *
        ((((2*Real.pi)⁻¹ : ℝ) : ℂ) * (β : ℂ)⁻¹ ^ 2 * ∫ τ : ℝ,
          torusFreeResolventSymbol L (parabolicAffineMass β τ) k *
          torusFreeResolventSymbol L (parabolicAffineMass β τ) l *
          angularFourier (fun t : ℝ ↦ Complex.exp (t : ℂ) * φ t) (-τ)) := by
  have hExp : Continuous (fun t : ℝ => Complex.exp (t : ℂ)) :=
    Complex.continuous_exp.comp Complex.continuous_ofReal
  have hD := hExp.mul hφ.continuous
  have hDcomp := hφs.mul_left (f := fun t : ℝ => Complex.exp (t : ℂ))
  have hA := angularFourier_laplaceTimeCutoff_integrable hφ hφs
  simp_rw [mul_comm (φ _)] at hA
  have heq : (𝓕 (fun t : ℝ => Complex.exp (t : ℂ)*φ t)) =
      fun s : ℝ => angularFourier (fun t : ℝ => Complex.exp (t : ℂ)*φ t) ((2*Real.pi)*s) := by
    funext s
    rw [angularFourier,mul_comm,mul_div_cancel_right₀ _ (mul_ne_zero (by norm_num) Real.pi_ne_zero)]
  have hAF : Integrable (𝓕 (fun t : ℝ => Complex.exp (t : ℂ)*φ t)) := by
    rw [heq]
    exact hA.comp_mul_left' (mul_ne_zero (by norm_num) Real.pi_ne_zero)
  exact torusHeatModeResponse_affineMass hβ hφT hD (hD.integrable_of_hasCompactSupport hDcomp) hAF k l x

theorem torusGaussianFourierResponse_affine {β T₀ : ℝ} (hβ : 0 < β) {χ : ℝ → ℝ}
    (hχ : ContDiff ℝ 2 χ) (hχs : HasCompactSupport χ) (hχT : tsupport χ ⊆ Ioo 0 T₀)
    (im : Bool) (σ : ℝ) (k l : Grid 4) (x : T) :
    testedTorusHeatResponse β T₀ (torusRealTimeFourierTest χ im (σ,periodLiftOperatorGrid k l)) x =
      torusGaussianFourierProjection im ((compactTorusCharacter L k x*compactTorusCharacter L (-l) x)*
        (((2*Real.pi)⁻¹:ℝ):ℂ)*(β:ℂ)⁻¹^2*
        (∫ τ, torusNumericalLaplaceCutoff (fun t => (χ t:ℂ)) (σ-τ) *
          torusFreeResolventSymbol L (parabolicAffineMass β τ) k *
          torusFreeResolventSymbol L (parabolicAffineMass β τ) (-l))) := by
  let e (t : ℝ) := Complex.exp ((-(σ*t):ℝ)*Complex.I)
  let a (t : ℝ) := (χ t:ℂ)
  let φ (t : ℝ) := e t*a t
  let ℓ := torusGaussianFourierProjection im
  have he : ContDiff ℝ 2 e := by
    have h₀ : ContDiff ℝ 2 (fun t : ℝ => -(σ*t)) := (contDiff_const.mul contDiff_id).neg
    exact Complex.contDiff_exp.comp ((Complex.ofRealCLM.contDiff.comp h₀).mul contDiff_const)
  have hC : ContDiff ℝ 2 φ :=
    he.mul (Complex.ofRealCLM.contDiff.comp hχ)
  have hA (t : ℝ) (ht : t ∉ Ioo (0:ℝ) T₀) : φ t = 0 := by
    have h₀ : t ∉ tsupport χ := fun h => ht (hχT h)
    have hZero : χ t = 0 := by
      by_contra ht0
      exact h₀ (subset_tsupport χ ht0)
    simp [φ,a,hZero]
  have haS : HasCompactSupport a := by
    have hS : Function.support a ⊆ Function.support χ := by intro t ht; simpa [a] using ht
    exact hχs.mono' (hS.trans (subset_tsupport χ))
  have hφS : HasCompactSupport φ := haS.mul_left
  have hE (t : ℝ) : ‖e t‖ = 1 := Complex.norm_exp_ofReal_mul_I _
  obtain ⟨B,hB⟩ := hχs.exists_bound_of_continuous hχ.continuous
  have hBP (t : ℝ) : ‖φ t‖ ≤ B := by rw [show φ t = e t*a t from rfl,norm_mul,hE,one_mul]; simpa [a] using hB t
  have hTest : torusRealTimeFourierTest (L := L) χ im (σ,periodLiftOperatorGrid k l) =
      fun z => ℓ (φ z.1*compactTorusCharacter L k z.2.1*compactTorusCharacter L (-l) z.2.2) := by
    funext z
    unfold torusRealTimeFourierTest
    rw [torusRealTimeCharacter_eq_product]
    have hk : (fun j => (periodLiftOperatorGrid k l) (Fin.castAdd 4 j)) = k := by
      funext j
      simp [periodLiftOperatorGrid]
    have hl : (fun j => (periodLiftOperatorGrid k l) (Fin.natAdd 4 j)) = -l := by
      funext j
      exact periodLiftEndpointJoin_natAdd ℤ (k,-l) j
    have hphase : -Complex.I*((σ*z.1:ℝ):ℂ) = ((-(σ*z.1):ℝ):ℂ)*Complex.I := by push_cast; ring
    rw [hk,hl,hphase]
    cases im <;> simp [ℓ,torusGaussianFourierProjection,φ,e,a,Complex.mul_re,Complex.mul_im] <;> ring
  rw [hTest,← torusHeatModeResponse_project hβ hC.continuous.measurable hBP k (-l) x ℓ,
    torusHeatModeResponse_affineMass_of_compactSupport hβ hA hC hφS]
  have hW (τ : ℝ) : angularFourier (fun t : ℝ => Complex.exp (t:ℂ)*φ t) (-τ) =
      torusNumericalLaplaceCutoff a (σ-τ) := by
    have h (t : ℝ) : Complex.exp (t:ℂ)*φ t = e t*(Complex.exp (t:ℂ)*a t) := by unfold φ; ring
    simp_rw [h]
    rw [angularFourier_time_modulation]
    rfl
  simp only [hW]
  apply congrArg ℓ
  rw [show (∫ τ : ℝ, torusFreeResolventSymbol L (parabolicAffineMass β τ) k*
      torusFreeResolventSymbol L (parabolicAffineMass β τ) (-l)*torusNumericalLaplaceCutoff a (σ-τ)) =
    ∫ τ : ℝ, torusNumericalLaplaceCutoff a (σ-τ) *
      torusFreeResolventSymbol L (parabolicAffineMass β τ) k*
      torusFreeResolventSymbol L (parabolicAffineMass β τ) (-l) from
      integral_congr_ae (.of_forall fun _ => by ring)]
  ring

end PAM4D
