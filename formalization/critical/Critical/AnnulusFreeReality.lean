import Critical.AnnulusFreeQuadMeasure
import Critical.AnnulusPointDiagonal
import Critical.AlarmConjugate

/-! The inverse heat ratio and both real heat test columns are invariant
under complex conjugation. This removes the imaginary row identically. -/
noncomputable section
namespace Critical.Tangent.FreeSum
open MeasureTheory FixedMass RealAxis Filter PAM4D Seed Modes
open scoped InnerProductSpace ENNReal FixedMass ComplexConjugate
local instance whirlColumnRealInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 470000

theorem conjugate_mode (f : UnitTorusL2) (k : Grid 4) :
    (torusOperatorFourierBasis 1).repr (unitTorusL2Conjugation f) k =
      conj ((torusOperatorFourierBasis 1).repr f (-k)) := by
  rw [HilbertBasis.repr_apply_apply,HilbertBasis.repr_apply_apply,torusOperatorFourierBasis_apply,
    torusOperatorFourierBasis_apply,← inner_unitTorusL2Conjugation,
    unitTorusL2Conjugation_mode,neg_neg]

theorem even_matrix (G : KineticMatrix) (k : Grid 4) :
    matrixSymbol G (-k) = matrixSymbol G k := by
  simp only [matrixSymbol,matrixForm,periodicFrequency,gridPoint,Pi.neg_apply,Int.cast_neg,
    mul_neg,neg_mul,neg_neg]

theorem diagonal_real (T : UnitTorusOperator) : PreservesReal (Reading.projected T) := by
  intro f
  apply (torusOperatorFourierBasis 1).repr.injective
  ext k
  rw [conjugate_mode,Reading.projected,torusFourierMultiplier_repr,
    torusFourierMultiplier_repr,conjugate_mode,map_mul,Complex.conj_ofReal]
  simp only [Reading.raw,neg_neg,add_comm]

namespace Weight
variable {r t : ℝ} (hr : 0 < r) (ht : 0 < t) (h : 2*t ≤ r^2) (hu : r^2 ≤ 1) (a : HeatSymbol)

theorem rescale_real (he : ∀ k, a.ω (-k) = a.ω k) :
    PreservesReal (rescale ht h hu a) := by
  intro f
  apply (torusOperatorFourierBasis 1).repr.injective
  ext k
  rw [conjugate_mode,rescale,torusFourierMultiplier_repr,torusFourierMultiplier_repr,
    conjugate_mode,map_mul,Complex.conj_ofReal,he]

theorem profile_real (he : ∀ k, a.ω (-k) = a.ω k) (x y : UnitTorus) :
    conj (profile hr ht h hu a x y) = profile hr ht h hu a x y := by
  unfold profile smooth sampler inbound
  have hp : 0 < r^2/512 := by positivity
  rw [map_smul,map_smul,rescale_heat,rescale_heat,physicalHeatVector_add hp,
    physicalHeatVector_add hp,← inner_unitTorusL2Conjugation,unitTorusL2Conjugation_smul,
    Complex.conj_ofReal,rescale_real ht h hu a he,unitTorusL2Conjugation_physicalHeatVector,
    unitTorusL2Conjugation_physicalHeatVector]

end Weight

theorem View.no_imaginary {n : ℕ} {N θ : ℝ} (v : View n N θ)
    (he : ∀ k, v.a.ω (-k) = v.a.ω k) (ℓ : ℝ) (y : UnitTorus × UnitTorus)
    (T : UnitTorusOperator) (hT : PreservesReal T) : v.imagpart ℓ y T = 0 := by
  apply v.vanish
  · intro u
    have hc : conj (v.window y u) = v.window y u := by
      rw [window,map_mul,Complex.conj_conj,Weight.profile_real _ _ _ _ _ he,
        Weight.profile_real _ _ _ _ _ he]
    have hi := congrArg Complex.im hc
    rw [Complex.conj_im] at hi
    linarith
  · intro u
    have hf : ((v.kernel T u).re:ℂ) = v.kernel T u :=
      physicalHeatSmoothedKernel_real_of_conjugation _ T hT u.1 u.2
    exact (congrArg Complex.im hf).symm

end Critical.Tangent.FreeSum
