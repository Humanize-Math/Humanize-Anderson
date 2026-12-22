import PaperAlignment.TalentiScreened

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




variable {s : ℝ} (hs : 0 < s) {v : H} {a : ℝ} {D : X → ℝ} {R : Form.Op}


variable {κ : ℝ}

/-- The two comparison operators solve the physical variational equations
against the full weak gradient domain. -/
def Comparison (v : H) (κ : ℝ) (D : X → ℝ) (R : Form.Op) : Prop :=
  ∃ P K : Form.Op, PhysicalInverse h hs v P ∧ PhysicalInverse h hs 0 K ∧
    (∀ Y, PhysicalInverse h hs v Y → Y = P) ∧
    (∀ Y, PhysicalInverse h hs 0 Y → Y = K) ∧
    (∀ f, 0 ≤ ⟪f,R f⟫_ℝ ∧ ⟪f,R f⟫_ℝ ≤ ⟪f,P f⟫_ℝ ∧
      ⟪f,P f⟫_ℝ ≤ κ⁻¹ * ⟪f,K f⟫_ℝ) ∧
    ((∀ᵐ x ∂μ, D x = 0) → R = P)

theorem physical_dom (hs' : s ≤ 1) (hk : 0 < κ) (hk' : κ ≤ 1)
    (hv : ‖v‖ ≤ (1-κ)*sharpConstant (Bᵀ*B)) (hr : Screen h hs v a D R) :
    Comparison h hs v κ D R := by
  have hh := potential_small h hv
  obtain ⟨⟨P,hP⟩,⟨K,hK⟩⟩ := Form.inverses hs hs' hk hk' hh
  have hp := physical_inverse h hP
  have hK' : PhysicalInverse h hs 0 (revertOp h K) :=
    physical_inverse h (by rw [potential_zero];exact hK)
  refine ⟨_,_,hp,hK',fun Y hY => inverse_unique h hs' hk hk' hv hY hp,
    fun Y hY => inverse_unique h hs' zero_lt_one le_rfl (by simp) hY hK',?_,?_⟩
  · intro f
    have ho := Form.order hk hk' hh (pull_screen h hs hr) hP hK (unitary h f)
    rwa [transform_pair,revert_pair h P,revert_pair h K] at ho
  · intro hz
    have he := Form.no_screen hk hk' hh (pull_screen h hs hr) hP ((quasi h).ae hz)
    exact (revert_transform h R).symm.trans (congrArg (revertOp h) he)

theorem budget_dom (hs' : s ≤ 1) {ν x t : ℝ} (hn : 0 < ν) (hn' : ν ≤ 1)
    (ht : t < 1+x)
    (hv : ‖v‖^2 ≤ 2*budget (Bᵀ*B) ν x t * leading (Bᵀ*B) x t)
    (hr : Screen h hs v a D R) :
    Comparison h hs v (1 - Real.sqrt (1-ν)) D R := by
  have hg : 0 < (Bᵀ*B).det := by
    rw [Matrix.det_mul,Matrix.det_transpose,← sq]
    exact sq_pos_of_ne_zero h
  have h₀ : Real.sqrt (1-ν) < 1 := by
    rw [Real.sqrt_lt' (by norm_num : (0:ℝ) < 1)]
    linarith only [hn]
  apply physical_dom h hs hs' (sub_pos.mpr h₀) (sub_le_self _ (Real.sqrt_nonneg _)) _ hr
  rw [sub_sub_cancel]
  exact budget_small hg ht hn' hv

#print axioms budget_dom

end Critical.Modes.Anisotropic
