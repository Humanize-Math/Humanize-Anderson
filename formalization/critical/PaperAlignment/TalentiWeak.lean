import PaperAlignment.TalentiPhysical
import PaperAlignment.TalentiHessian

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



def WeakElliptic (G : KineticMatrix) (u F : X → ℝ) :=
  ∀ k : RareWeakPDETest, (∫ x, u x * negative G k x) = ∫ x, F x * k.value x

theorem weak_pull {u F u' F' : X → ℝ}
    (hu : u' =ᵐ[μ] pullFun h u) (hf : F' =ᵐ[μ] pullFun h F)
    (hw : WeakElliptic (Bᵀ*B) u F) :
    hasWeakNegativeLaplacian4 u' F' := by
  intro k
  let l := testBack h k
  calc
    _ = ∫ x, jac B * (u (change h x) * negative (Bᵀ*B) l (change h x)) := by
      apply integral_congr_ae
      filter_upwards [hu] with x hx
      rw [hx,pullFun,negative_back,mul_assoc]
    _ = jac B * (|B.det|⁻¹ * ∫ x, F x * l.value x) := by
      rw [integral_const_mul,change_integral h (fun x => u x * negative (Bᵀ*B) l x),hw l]
    _ = ∫ x, jac B * (F (change h x) * l.value (change h x)) := by
      rw [integral_const_mul,change_integral h (fun x => F x * l.value x)]
    _ = _ := by
      apply integral_congr_ae
      filter_upwards [hf] with x hx
      rw [hx,pullFun,test_apply,mul_assoc]

theorem integrable_pull {f : X → ℝ} (hf : Integrable f μ) :
    Integrable (fun x => f (change h x)) μ := by
  have he : Integrable f (Measure.map (change h) μ) := by
    rw [change_law]
    exact hf.smul_measure ENNReal.ofReal_ne_top
  exact he.comp_measurable (change h).continuous.measurable

def transform (P : Form.Op) : Form.Op :=
  (unitary h).toContinuousLinearEquiv.toContinuousLinearMap.comp
    (P.comp (unitary h).symm.toContinuousLinearEquiv.toContinuousLinearMap)

theorem transform_apply (P : Form.Op) (f : H) :
    transform h P f = unitary h (P ((unitary h).symm f)) := rfl

theorem revert_transform (P : Form.Op) : revertOp h (transform h P) = P := by
  ext f : 1
  simp [revert_apply,transform_apply]

theorem transform_pair (P : Form.Op) (f : H) :
    ⟪unitary h f,transform h P (unitary h f)⟫_ℝ = ⟪f,P f⟫_ℝ := by
  rw [transform_apply,LinearIsometryEquiv.symm_apply_apply,LinearIsometryEquiv.inner_map_map]

end Critical.Modes.Anisotropic
