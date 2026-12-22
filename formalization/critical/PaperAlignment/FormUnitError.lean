import PaperAlignment.FormUnitHeat

/-! Transport the weighted profile bound to any larger observation radius. -/
noncomputable section
namespace Critical.Form.Units
open FixedMass PAM4D MeasureTheory Filter Set
open scoped ENNReal InnerProductSpace Topology
set_option maxHeartbeats 1300000
set_option synthInstance.maxHeartbeats 150000
set_option maxRecDepth 3000

variable {a b t : ℝ} (ha : 0 < a)
local notation "μ" => (volume : Measure (Coordinates 4))



open Critical.Shield.Alarm.Weighted

theorem bounded_test (h₁ : 1 ≤ a) {f : H} {A : ℝ} (hf : BoundedTest f A) :
    BoundedTest (dilate (inv_pos.mpr ha) f) (a^10*A) := by
  obtain ⟨g,he,hg⟩ := hf
  let d : C(X,ℝ) := ⟨scaled a⁻¹ g,by unfold scaled; fun_prop⟩
  refine ⟨d,dilate_coe (inv_pos.mpr ha) he,?_⟩
  intro x
  have hx : 1+‖x‖ ≤ a*(1+‖a⁻¹ • x‖) := by
    rw [norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr ha.le),mul_add,mul_one,
      ← mul_assoc,mul_inv_cancel₀ ha.ne',one_mul]
    exact add_le_add_right h₁ _
  change (1+‖x‖)^12*‖a⁻¹^2*g (a⁻¹ • x)‖ ≤ _
  rw [norm_mul,Real.norm_of_nonneg (sq_nonneg _)]
  refine (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) hx 12)
    (by positivity)).trans ?_
  refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left (hg (a⁻¹ • x))
    (pow_nonneg ha.le 10))
  field_simp
  <;> ring

def transported (T : Op) : Op :=
  let D := (dilate (inv_pos.mpr ha)).toContinuousLinearMap
  a^2 • (D.adjoint ∘L (T ∘L D))

theorem paired (T : Op) (f g : H) :
    let D := dilate (inv_pos.mpr ha)
    ⟪transported ha T f,g⟫_ℝ = a^2 * ⟪T (D f),D g⟫_ℝ := by
  simp only [transported,ContinuousLinearMap.smul_apply,ContinuousLinearMap.comp_apply,
    real_inner_smul_left,ContinuousLinearMap.adjoint_inner_left]
  rfl

theorem weighted (h₁ : 1 ≤ a) {T : ℕ → Op} {h : H} {t η : ℕ → ℝ}
    (hu : UniformError T h t η) :
    UniformError (fun j => transported ha (T j)) (dilate ha h)
      (fun j => t j/a^2) (fun j => η j/a) := by
  obtain ⟨C,p,hC,hh⟩ := hu
  refine ⟨C*a^24,p,by positivity,?_⟩
  intro j u v A B hu hv
  have hb := hh j _ _ _ _ (bounded_test ha h₁ hu) (bounded_test ha h₁ hv)
  dsimp only at hb ⊢
  rw [paired,profile,← mul_sub,norm_mul,Real.norm_of_nonneg (sq_nonneg _)]
  refine (mul_le_mul_of_nonneg_left hb (sq_nonneg _)).trans_eq ?_
  field_simp
  ring

end Critical.Form.Units
