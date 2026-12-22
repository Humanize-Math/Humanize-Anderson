import Critical.ShortLegs
import Critical.ShortGreenMeasure

/-! The leading contraction is evaluated using the finite heat
measure for the actual anisotropic short Green operator. -/
noncomputable section
namespace Critical.ShortTest.HeatVectors
open FixedMass PAM4D MeasureTheory Modes
open scoped FixedMass InnerProductSpace ComplexConjugate
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 420000
set_option synthInstance.maxHeartbeats 120000
variable {w : ℝ} (hw : 0 < w) (h₁ : w ≤ 1) (z : Record.Box)

def green := (green_measure hw z).choose

theorem finite_green : IsFiniteMeasure (green hw z) :=
  (green_measure hw z).choose_spec.1

def profile (w : ℝ) (z : Record.Box) (x : UnitTorus) := (ψContinuous w z x).re

def cubicProfile (w : ℝ) (z : Record.Box) : C(UnitTorus,ℂ) :=
  ⟨fun x => ((w^4 * profile w z x ^ 3 : ℝ) : ℂ),by unfold profile; fun_prop⟩

private theorem ψ_real : ∀ᵐ x ∂(volume : Measure UnitTorus), (ψ hw h₁ z x).im = 0 := by
  let f := ψ hw h₁ z
  have hf : ∀ k, (torusOperatorFourierBasis 1).repr f k = (ψCoeff w z k : ℂ) :=
    ψ_coeff hw h₁ z
  have hj : unitTorusL2Conjugation f = f := by
    apply (torusOperatorFourierBasis 1).repr.injective
    ext k
    have hc := unitTorusL2Conjugation_inner (torusOperatorMode 1 (-k)) f
    rw [unitTorusL2Conjugation_mode,neg_neg] at hc
    have hv (l : Grid 4) : ⟪torusOperatorMode 1 l, f⟫_ℂ = (ψCoeff w z l : ℂ) := by
      simpa only [HilbertBasis.repr_apply_apply,torusOperatorFourierBasis_apply] using hf l
    rw [hf,HilbertBasis.repr_apply_apply,torusOperatorFourierBasis_apply,
      hc,hv,Complex.conj_ofReal]
    simp [ψCoeff,matrixSymbol,matrixForm,periodicFrequency,gridPoint]
  filter_upwards [unitTorusL2Conjugation_coe f] with x hx
  rw [hj] at hx
  have hi := congrArg Complex.im hx
  rw [Complex.conj_im] at hi
  change (f x).im = 0
  linarith only [hi]

theorem cubic_profile_ae :
    ⇑(ψCube hw h₁ z) =ᵐ[(volume : Measure UnitTorus)] ⇑(cubicProfile w z) := by
  filter_upwards [ψCube_ae hw h₁ z,ψ_ae hw h₁ z,ψ_real hw h₁ z] with x h₁' h₂ hr
  have he : (profile w z x : ℂ) = ψ hw h₁ z x := by
    rw [profile,← h₂]
    exact Complex.ext rfl hr.symm
  rw [h₁']
  change _ = ((w^4 * profile w z x ^ 3 : ℝ) : ℂ)
  simp only [Complex.ofReal_mul,Complex.ofReal_pow,he]

theorem cube_contraction :
    (⟪ψCube hw h₁ z,K w z (ψCube hw h₁ z)⟫_ℂ).re =
      w^8 * ∫ p, (profile w z p.1)^3 * (profile w z p.2)^3 ∂green hw z := by
  rw [(green_measure hw z).choose_spec.2 (cubicProfile w z) (cubicProfile w z)
    _ _ (cubic_profile_ae hw h₁ z) (cubic_profile_ae hw h₁ z)]
  rw [← integral_const_mul]
  let F (p : Ends) := w^8 * (profile w z p.1^3 * profile w z p.2^3)
  have he (p : Ends) : conj (cubicProfile w z p.1) * cubicProfile w z p.2 = (F p : ℂ) := by
    change conj ((w^4 * profile w z p.1 ^ 3 : ℝ) : ℂ) *
      ((w^4 * profile w z p.2 ^ 3 : ℝ) : ℂ) = _
    rw [Complex.conj_ofReal,← Complex.ofReal_mul]
    congr 1
    unfold F
    ring
  simp_rw [he,integral_complex_ofReal,Complex.ofReal_re]
  rfl

end Critical.ShortTest.HeatVectors
