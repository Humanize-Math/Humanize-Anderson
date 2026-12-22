import PaperAlignment.TalentiLift

/-! The physical Euclidean L² isometry induced by x = Bᵀ y. -/
noncomputable section
namespace Critical.Modes.Anisotropic
open PAM4D FixedMass MeasureTheory Matrix Filter
open Form (H V grad)
open scoped Matrix ENNReal InnerProductSpace
set_option maxHeartbeats 1300000
set_option synthInstance.maxHeartbeats 145000
set_option maxRecDepth 3100

variable {B : KineticMatrix} (h : B.det ≠ 0)
local notation "μ" => (volume : Measure X)



def hessianPair (G : KineticMatrix) (F : X →L[ℝ] X →L[ℝ] ℝ) :=
  ∑ i, ∑ j, G i j * F (Pi.single i 1) (Pi.single j 1)

theorem second_split (F : X →L[ℝ] X →L[ℝ] ℝ) (v : X) :
    F v v = ∑ i, ∑ j, v i * v j * F (Pi.single i 1) (Pi.single j 1) := by
  let L := (ContinuousLinearMap.apply ℝ ℝ v).comp F
  have he : F v v = ∑ i, v i * F (Pi.single i 1) v := split_test L v
  rw [he]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [split_test (F (Pi.single i 1)) v,Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ => (mul_assoc _ _ _).symm

theorem hessian_gram (B : KineticMatrix) (F : X →L[ℝ] X →L[ℝ] ℝ) :
    hessianPair (Bᵀ*B) F = ∑ k, F (B k) (B k) := by
  simp only [hessianPair,Matrix.mul_apply,Matrix.transpose_apply,Finset.sum_mul,second_split F (B _)]
  rw [Finset.sum_comm (f := fun k i => ∑ j, B k i * B k j *
    F (Pi.single i 1) (Pi.single j 1))]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_comm

def negative (G : KineticMatrix) (k : RareWeakPDETest) (z : X) :=
  - hessianPair G (fderiv ℝ (fderiv ℝ k.value) z)

theorem directional_second (k : RareWeakPDETest) (d x : X) :
    rareDirectionalDerivative d (rareDirectionalDerivative d k.value) x =
      fderiv ℝ (fderiv ℝ k.value) x d d := by
  rw [rareDirectionalSecond_eq_iteratedFDeriv k.smooth,iteratedFDeriv_two_apply]

theorem negative_eq (B : KineticMatrix) (k : RareWeakPDETest) (x : X) :
    negative (Bᵀ*B) k x = -∑ i,
      rareDirectionalDerivative (B i) (rareDirectionalDerivative (B i) k.value) x := by
  simp_rw [negative,hessian_gram,directional_second]

def testBack (k : RareWeakPDETest) : RareWeakPDETest :=
  ⟨k.value ∘ (change h).symm,k.smooth.comp (change h).symm.contDiff,
    k.compact.comp_homeomorph (change h).symm.toHomeomorph⟩

theorem test_apply (k : RareWeakPDETest) (x : X) :
    (testBack h k).value (change h x) = k.value x := by
  simp [testBack]

theorem directional_back {g : X → ℝ} (hg : ContDiff ℝ (⊤ : ℕ∞) g) (i : Fin 4) :
    rareDirectionalDerivative (B i) (g ∘ (change h).symm) =
      (rareDirectionalDerivative (Pi.single i 1) g) ∘ (change h).symm := by
  ext x
  obtain ⟨y,rfl⟩ := (change h).surjective x
  rw [Function.comp_apply,ContinuousLinearEquiv.symm_apply_apply]
  simpa only [change_basis] using pull_test (change h) (Pi.single i 1) g hg y

theorem negative_back (k : RareWeakPDETest) (x : X) :
    negative (Bᵀ*B) (testBack h k) (change h x) = k.negativeLaplacian x := by
  rw [negative_eq,← rareStrongNegLaplacian_eq_test k,rareStrongNegLaplacian]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  rw [show (testBack h k).value = k.value ∘ (change h).symm from rfl, directional_back h k.smooth i,
    directional_back h (rareDirectionalDerivative_contDiff k.smooth _) i,
    Function.comp_apply,ContinuousLinearEquiv.symm_apply_apply]

end Critical.Modes.Anisotropic
