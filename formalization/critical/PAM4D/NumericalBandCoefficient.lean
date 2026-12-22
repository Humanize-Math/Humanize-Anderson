import PAM4D.TorusActualHigherBandCumulant
import PAM4D.TorusSectorSusceptibilityScaling
import PAM4D.TorusSectorBareConjugation

/-! Actual centered numerical band coefficients and exact scaling of the coupling. -/

open Filter Function MeasureTheory Finset Polynomial
open scoped BigOperators Classical ContinuousMap Polynomial

noncomputable section
namespace PAM4D

variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
variable {L : ℝ} [Fact (0 < L)]
local notation "T" => PAMTorus L
local notation "Op" => PhysicalTorusOperator L

def numericalActualBandOperator (A : Ω → C(T,ℂ)) (hAM : StronglyMeasurable A)
    (hMom : ∀ d : ℕ, Integrable (fun ω => (1+‖A ω‖)^d) P) (N : ℕ) (g : ℝ) (m : ℂ) (ω : Ω) :
    Op[X] := torusSectorMassParametrix (N+1) (torusMultiplication ((g:ℂ) • A ω))
      ((range (N/2+1)).erase 0) (fun q z => (torusSectorBarePolynomial A hAM hMom N g z).coeff (2*q)) m

def numericalActualBandMode (A : Ω → C(T,ℂ)) (hAM : StronglyMeasurable A)
    (hMom : ∀ d : ℕ, Integrable (fun ω => (1+‖A ω‖)^d) P) (N j : ℕ) (g : ℝ) (m : ℂ)
    (k l : Grid 4) (ω : Ω) : ℂ :=
  torusOperatorKernelCoeff ((numericalActualBandOperator A hAM hMom N g m ω).coeff j) k (-l)

def numericalActualBandCoefficient (A : Ω → C(T,ℂ)) (hAM : StronglyMeasurable A)
    (hMom : ∀ d : ℕ, Integrable (fun ω => (1+‖A ω‖)^d) P) (N j : ℕ) (g : ℝ) (m : ℂ)
    {S : Finset (Grid 4)} (w : ↥S × ↥S → ℂ) (ω : Ω) : ℂ :=
  numericalBandObservation L S w (fun x v =>
    numericalActualBandMode A hAM hMom N j g m x.1.1 x.2.1 v -
      ∫ η, numericalActualBandMode A hAM hMom N j g m x.1.1 x.2.1 η ∂P) ω

theorem numericalActualBandMode_rescale (A : Ω → C(T,ℂ)) (hAM : StronglyMeasurable A)
    (hMom : ∀ d : ℕ, Integrable (fun ω => (1+‖A ω‖)^d) P) (N j : ℕ) (g v : ℝ) (m : ℂ)
    (k l : Grid 4) (ω : Ω) :
    numericalActualBandMode A hAM hMom N j (v*g) m k l ω =
      (v:ℂ)^j * numericalActualBandMode A hAM hMom N j g m k l ω := by
  have h := torusSectorNormalizedParametrix_rescaleCoupling A hAM hMom g v m N ω
  change numericalActualBandOperator A hAM hMom N (v*g) m ω =
    rescaleCoupling v (numericalActualBandOperator A hAM hMom N g m ω) at h
  unfold numericalActualBandMode
  rw [h,rescaleCoupling_coeff,← Complex.coe_smul,Complex.ofReal_pow,← torusOperatorKernelCoeffCLM_apply,
    map_smul,torusOperatorKernelCoeffCLM_apply]
  rfl

theorem numericalActualBandCoefficient_rescale (A : Ω → C(T,ℂ)) (hAM : StronglyMeasurable A)
    (hMom : ∀ d : ℕ, Integrable (fun ω => (1+‖A ω‖)^d) P) (N j : ℕ) (g v : ℝ) (m : ℂ)
    {S : Finset (Grid 4)} (w : ↥S × ↥S → ℂ) (ω : Ω) :
    numericalActualBandCoefficient A hAM hMom N j (v*g) m w ω =
      (v:ℂ)^j * numericalActualBandCoefficient A hAM hMom N j g m w ω := by
  unfold numericalActualBandCoefficient numericalBandObservation
  simp_rw [numericalActualBandMode_rescale,integral_const_mul,← mul_sub]
  conv_rhs => rw [← mul_assoc, mul_comm ((v:ℂ)^j),mul_assoc,Finset.mul_sum]
  congr 1
  apply sum_congr rfl
  intro q _
  ring

theorem numericalActualBandMode_expansion (A : Ω → C(T,ℂ)) (hAM : StronglyMeasurable A)
    (hMom : ∀ d : ℕ, Integrable (fun ω => (1+‖A ω‖)^d) P) (N j : ℕ) (hj : 0 < j) (g : ℝ)
    {u m : ℂ} (hu : ‖u‖ = 1) (huRe : 0 < u.re) (hmu : 0 < (m*u).re)
    (k l : Grid 4) (ω : Ω) :
    let b := torusSectorBarePolynomial A hAM hMom N g m
    let Q := ∑ d ∈ (range (N/2+1)).erase 0, monomial (2*d) (b.coeff (2*d))
    numericalActualBandMode A hAM hMom N j g m k l ω =
      (torusFreeResolventSymbol L m k * torusFreeResolventSymbol L m (-l) * ((L⁻¹^4:ℝ):ℂ)) *
        wilsonOperatorFourierObservation (wilsonVertexOnGreen (torusContinuousSectorResolvent m)
          (monomial 1 (g:ℂ)) Q N j (A ω)) k l := by
  intro b Q
  have h := torusSectorParametrix_terminalFourier N j hj hu huRe hmu hmu (torusFreeDenominator_angled_lower hu huRe.le)
    (A ω) (g:ℂ) ((range (N/2+1)).erase 0) (fun q => b.coeff (2*q)) k (-l)
  unfold numericalActualBandMode numericalActualBandOperator torusSectorMassParametrix
  rw [torusSectorMassResolvent_eq_ray hu huRe hmu]
  simpa only [neg_neg] using h

theorem numericalActualBandMode_envelope (A : Ω → C(T,ℂ)) (hAM : StronglyMeasurable A)
    (hMom : ∀ d : ℕ, Integrable (fun ω => (1+‖A ω‖)^d) P) (N j : ℕ) (hj : 0 < j) (hjN : j ≤ N)
    (g : ℝ) {u m : ℂ} (hu : ‖u‖ = 1) (huRe : 0 < u.re) (hmu : 0 < (m*u).re) (k l : Grid 4) :
    MomentEnveloped (fun ω => 1+‖A ω‖) (numericalActualBandMode A hAM hMom N j g m k l) := by
  let b := torusSectorBarePolynomial A hAM hMom N g m
  let Q := ∑ d ∈ (range (N/2+1)).erase 0, monomial (2*d) (b.coeff (2*d))
  let K := torusContinuousSectorResolvent (L := L) m
  let c := torusFreeResolventSymbol L m k * torusFreeResolventSymbol L m (-l) * ((L⁻¹^4:ℝ):ℂ)
  let 𝒜 := momentEnvelopeAlgebra (fun ω => 1+‖A ω‖) (fun ω => le_add_of_nonneg_right (norm_nonneg (A ω)))
  have hEq : numericalActualBandMode A hAM hMom N j g m k l =
      (algebraMap ℂ (Ω → ℂ) c) * fun ω =>
        wilsonOperatorFourierObservation (wilsonVertexOnGreen K (monomial 1 (g:ℂ)) Q N j (A ω)) k l :=
    funext (numericalActualBandMode_expansion A hAM hMom N j hj g hu huRe hmu k l)
  rw [hEq]
  exact 𝒜.mul_mem (𝒜.algebraMap_mem _) (wilsonOperatorFourierObservation_envelope K _ Q hjN A hAM k l)

theorem numericalActualBandCoefficient_envelope (A : Ω → C(T,ℂ)) (hAM : StronglyMeasurable A)
    (hMom : ∀ d : ℕ, Integrable (fun ω => (1+‖A ω‖)^d) P) (N j : ℕ) (hj : 0 < j) (hjN : j ≤ N)
    (g : ℝ) {u m : ℂ} (hu : ‖u‖ = 1) (huRe : 0 < u.re) (hmu : 0 < (m*u).re)
    {S : Finset (Grid 4)} (w : ↥S × ↥S → ℂ) :
    MomentEnveloped (fun ω => 1+‖A ω‖) (numericalActualBandCoefficient A hAM hMom N j g m w) := by
  let 𝒜 := momentEnvelopeAlgebra (fun ω => 1+‖A ω‖) (fun ω => le_add_of_nonneg_right (norm_nonneg (A ω)))
  let C (x : ↥S × ↥S) (ω : Ω) := numericalActualBandMode A hAM hMom N j g m x.1.1 x.2.1 ω
  let R (x : ↥S × ↥S) := (algebraMap ℂ (Ω → ℂ) (w x)) *
    (C x - algebraMap ℂ (Ω → ℂ) (∫ η, C x η ∂P))
  let a : ℂ := ((L⁻¹^4:ℝ):ℂ)
  have hEq : numericalActualBandCoefficient A hAM hMom N j g m w =
      (algebraMap ℂ (Ω → ℂ) a)*∑ x, R x := funext (fun ω => by
    unfold numericalActualBandCoefficient numericalBandObservation
    simp only [Pi.mul_apply,Finset.sum_apply,R,C,a,Pi.sub_apply,Pi.algebraMap_apply]
    rfl)
  rw [hEq]
  apply 𝒜.mul_mem (𝒜.algebraMap_mem _)
  apply 𝒜.sum_mem
  intro x _
  exact 𝒜.mul_mem (𝒜.algebraMap_mem _) (𝒜.sub_mem
    (numericalActualBandMode_envelope A hAM hMom N j hj hjN g hu huRe hmu x.1.1 x.2.1) (𝒜.algebraMap_mem _))

end PAM4D
