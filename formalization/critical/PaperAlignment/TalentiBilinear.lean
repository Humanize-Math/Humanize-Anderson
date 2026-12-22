import PaperAlignment.TalentiUnlift
import PaperAlignment.FormEquality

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


def kineticPair (G : KineticMatrix) (x y : V) :=
  ∑ i, ⟪grad i x,row y (G i)⟫_ℝ

theorem kinetic_pair_formula (G : KineticMatrix) (x y : V) :
    kineticPair G x y = ∑ i, ∑ j, G i j * ⟪grad i x,grad j y⟫_ℝ := by
  simp only [kineticPair,row,inner_sum,real_inner_smul_right]

theorem kinetic_pair_pull (x y : V) :
    ∑ i, ⟪grad i (lift h x),grad i (lift h y)⟫_ℝ = kineticPair (Bᵀ*B) x y := by
  simp_rw [grad_lift,LinearIsometryEquiv.inner_map_map]
  unfold kineticPair
  simp_rw [← row_mul,inner_sum,real_inner_smul_right,Matrix.transpose_apply]
  rw [Finset.sum_comm (f := fun i j => B j i * ⟪grad i x,row y (B j)⟫_ℝ)]
  apply Finset.sum_congr rfl
  intro i _
  conv_lhs => lhs; rw [row]
  simp only [sum_inner,real_inner_smul_left]

theorem potential_pair_pull (v : H) (x y : V) :
    Form.potential (potential h v) (lift h x) (lift h y) = Form.potential v x y := by
  let f (z : X) := v z * (Form.value x z * Form.value y z)
  have he : Form.potential (potential h v) (lift h x) (lift h y) =
      ∫ z, |B.det| * f (change h z) := by
    unfold Form.potential
    rw [value_lift,value_lift]
    apply integral_congr_ae
    filter_upwards [potential_coe h v,unitary_coe h (Form.value x),unitary_coe h (Form.value y)]
      with z hv hx hy
    rw [hv,hx,hy,pullFun,pullFun,← jac_sq]
    unfold f
    ring
  rw [he,integral_const_mul,change_integral,mul_inv_cancel_left₀ (abs_pos.mpr h).ne']
  rfl

def revertOp (P : Form.Op) : Form.Op :=
  ((unitary h).symm.toContinuousLinearEquiv.toContinuousLinearMap).comp
    (P.comp (unitary h).toContinuousLinearEquiv.toContinuousLinearMap)

theorem revert_apply (P : Form.Op) (f : H) :
    revertOp h P f = (unitary h).symm (P (unitary h f)) := rfl

theorem revert_pair (P : Form.Op) (f g : H) :
    ⟪unitary h f,P (unitary h g)⟫_ℝ = ⟪f,revertOp h P g⟫_ℝ := by
  rw [revert_apply,← (unitary h).inner_map_map f ((unitary h).symm _),
    LinearIsometryEquiv.apply_symm_apply]

variable {s : ℝ} (hs : 0 < s)

def correction := revertOp h (rareEuclideanCorrection hs)

def bilinear (v : H) (x y : V) :=
  kineticPair (Bᵀ*B) x y + ⟪Form.value x,correction h hs (Form.value y)⟫_ℝ -
    Form.potential v x y

theorem form_lift (v : H) (x y : V) :
    Form.Q hs (potential h v) (lift h x) (lift h y) = bilinear h hs v x y := by
  change Form.raw _ _ _ _ = _
  rw [Form.raw,kinetic_pair_pull,potential_pair_pull,value_lift,value_lift,revert_pair]
  rfl

end Critical.Modes.Anisotropic
