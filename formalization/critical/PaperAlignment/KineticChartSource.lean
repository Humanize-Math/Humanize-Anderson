import PaperAlignment.KineticChartImage

noncomputable section
namespace Critical.Modes.Anisotropic
open Filter Function MeasureTheory PAM4D FixedMass Set
open scoped BigOperators ComplexConjugate ContDiff ENNReal InnerProductSpace Topology FixedMass Matrix
set_option maxHeartbeats 960000
set_option maxRecDepth 3100


open Form (H)
variable {B : KineticMatrix} (h : B.det ≠ 0)

def source (u : RareWeakPDETest) := u.asLp + u.negativeLaplacianAsLp

theorem unitary_test (u : RareWeakPDETest) :
    unitary h (testBack h u).asLp = jac B • u.asLp := by
  apply Lp.ext
  filter_upwards [pull_coe h (test_coe (testBack h u)),Lp.coeFn_smul (jac B) u.asLp,
    test_coe u] with x hx hy hz
  change pull h (testBack h u).asLp x = _
  rw [hx,hy,Pi.smul_apply,hz,pullFun,test_apply,smul_eq_mul]

theorem unitary_image (u : RareWeakPDETest) :
    unitary h (image (Bᵀ*B) (testBack h u)) = jac B • u.negativeLaplacianAsLp := by
  apply Lp.ext
  have he : ⇑u.negativeLaplacianAsLp =ᵐ[volume] u.negativeLaplacian := MemLp.coeFn_toLp _
  filter_upwards [pull_coe h (image_coe (Bᵀ*B) (testBack h u)),
    Lp.coeFn_smul (jac B) u.negativeLaplacianAsLp,he] with x hx hy hz
  change pull h (image _ _) x = _
  rw [hx,hy,Pi.smul_apply,hz,pullFun,negative_back,smul_eq_mul]

theorem unitary_back (u : RareWeakPDETest) :
    (unitary h).symm u.asLp = (jac B)⁻¹ • (testBack h u).asLp := by
  apply (unitary h).injective
  rw [LinearIsometryEquiv.apply_symm_apply,map_smul,unitary_test,inv_smul_smul₀ (jac_pos h).ne']

theorem unitary_source (u : RareWeakPDETest) :
    (unitary h).symm (source u) = (jac B)⁻¹ •
      ((testBack h u).asLp + image (Bᵀ*B) (testBack h u)) := by
  apply (unitary h).injective
  rw [LinearIsometryEquiv.apply_symm_apply,map_smul,map_add,unitary_test,unitary_image,
    ← smul_add,inv_smul_smul₀ (jac_pos h).ne']
  rfl

theorem identity_image (u : RareWeakPDETest) : image 1 u = u.negativeLaplacianAsLp := by
  apply Lp.ext
  have he : ⇑u.negativeLaplacianAsLp =ᵐ[volume] u.negativeLaplacian := MemLp.coeFn_toLp _
  refine (image_coe 1 u).trans (.trans (.of_forall fun x => ?_) he.symm)
  have he' := negative_eq 1 u x
  simp only [Matrix.transpose_one,Matrix.one_mul] at he'
  rw [he',← rareStrongNegLaplacian_eq_test u,rareStrongNegLaplacian]
  have hi (i : Fin 4) : (1:KineticMatrix) i = Pi.single i 1 := by
    ext j
    simp [Matrix.one_apply,Pi.single_apply,eq_comm]
  simp_rw [hi]

end Critical.Modes.Anisotropic
