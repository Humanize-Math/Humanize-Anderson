import PaperAlignment.TalentiBilinear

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



variable {s κ : ℝ} {hs : 0 < s} {v : H} {P R : Form.Op}

theorem gram_constant (B : KineticMatrix) :
    sharpConstant (Bᵀ*B) = Real.sqrt sobolevSq * jac B := by
  rw [sharpConstant,Matrix.det_mul,Matrix.det_transpose,← sq,Real.sqrt_sq_eq_abs,jac]

theorem potential_small (hv : ‖v‖ ≤ (1-κ)*sharpConstant (Bᵀ*B)) :
    ‖potential h v‖ ≤ (1-κ)*Real.sqrt sobolevSq := by
  rw [potential_norm,inv_mul_le_iff₀ (jac_pos h)]
  rw [gram_constant] at hv
  exact hv.trans_eq (by ring)

theorem potential_zero : potential h 0 = 0 := by simp [potential]

/-- Test the equation in the original coordinates against every weak H¹ function. -/
def PhysicalInverse (hs : 0 < s) (v : H) (P : Form.Op) : Prop :=
  ∀ f : H, ∃ x : V, Form.value x = P f ∧
    ∀ z : V, bilinear h hs v x z = ⟪f,Form.value z⟫_ℝ

theorem physical_inverse (hp : Form.IsInverse hs (potential h v) P) :
    PhysicalInverse h hs v (revertOp h P) := by
  obtain ⟨U,hU,rfl⟩ := hp
  intro f
  let x := U (unitary h f)
  refine ⟨lift (inv_det h) x,rfl,?_⟩
  intro z
  rw [← form_lift,lift_back]
  exact (hU _ (lift h z)).trans ((unitary h).inner_map_map f (Form.value z))

theorem equiv_solves {x : V} {f : H}
    (hx : ∀ z, bilinear h hs v x z = ⟪f,Form.value z⟫_ℝ) (z : V) :
    Form.Q hs (potential h v) (lift h x) z = ⟪unitary h f,Form.value z⟫_ℝ := by
  have he := (form_lift h hs v x (lift (inv_det h) z)).trans (hx _)
  rw [lift_back,← (unitary h).inner_map_map f,← value_lift,lift_back] at he
  exact he

theorem inverse_unique (hs' : s ≤ 1) (hk : 0 < κ) (hk' : κ ≤ 1)
    (hv : ‖v‖ ≤ (1-κ)*sharpConstant (Bᵀ*B))
    (hp : PhysicalInverse h hs v P) (hr : PhysicalInverse h hs v R) : P = R := by
  apply ContinuousLinearMap.ext
  intro f
  obtain ⟨x,hx,hx'⟩ := hp f
  obtain ⟨y,hy,hy'⟩ := hr f
  let z := lift h x - lift h y
  have he : Form.Q hs (potential h v) z z = 0 := by
    change Form.Q hs (potential h v) (lift h x - lift h y) z = 0
    rw [map_sub (Form.Q hs (potential h v)),LinearMap.sub_apply,equiv_solves h hx',equiv_solves h hy',sub_self]
  have hb := (Form.lower hs hs' hk hk' (potential_small h hv) z).trans_eq he
  have hz : lift h x = lift h y := by
    apply Classical.byContradiction
    intro hn
    have hz : 0 < ‖z‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hn)
    exact (not_lt.mpr hb) (by positivity)
  have he := congrArg Form.value hz
  rw [value_lift,value_lift,hx,hy] at he
  exact (unitary h).injective he

end Critical.Modes.Anisotropic
