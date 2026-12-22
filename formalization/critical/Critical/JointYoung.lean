import Critical.JointRemainder

/-! A quadratic mask increment and the two fourth moments of the
heat-smoothed response control one insertion pairing. -/
noncomputable section
namespace Critical.Shield.Method
open PAM4D FixedMass MeasureTheory Filter Readout Shield Modes
open scoped FixedMass InnerProductSpace ContinuousMap Topology
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 320000
set_option synthInstance.maxHeartbeats 95000

def maskEnergy (a b : C(UnitTorus,ℝ)) :=
  ∫ x, (a x-b x)^2 ∂(volume : Measure UnitTorus)

def fourth (f : UnitTorusL2) := ∫ x, ‖f x‖^4 ∂(volume : Measure UnitTorus)

private theorem young (x y z : ℝ) {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    |x| * y * z ≤ b/a * x^2 + a/b * (y^4+z^4) := by
  have h : 0 ≤ (2*b*|x| - a*y*z)^2 := sq_nonneg _
  have he : 0 ≤ a^2*((y^2-z^2)^2 + (y^4+z^4)) :=
    mul_nonneg (sq_nonneg _) (add_nonneg (sq_nonneg _) (by positivity))
  have hf : 0 ≤ a^2*(y^4+z^4) := by positivity
  apply le_of_mul_le_mul_left _ (mul_pos ha hb)
  field_simp
  nlinarith only [h,he,hf,show (|x|)^2*b^2 = x^2*b^2 by rw [sq_abs]]

theorem mask_pair_bound (a b : C(UnitTorus,ℝ)) (f g : UnitTorusL2)
    (hf : Integrable (fun x => ‖f x‖^4) (volume : Measure UnitTorus))
    (hg : Integrable (fun x => ‖g x‖^4) (volume : Measure UnitTorus))
    {D H : ℝ} (hd : 0 < D) (hh : 0 < H) :
    ‖⟪f,(Screen.multiplication a - Screen.multiplication b) g⟫_ℂ‖ ≤
      H/D * maskEnergy a b + D/H * (fourth f + fourth g) := by
  have hm : Integrable (fun x => (a x - b x)^2) (volume : Measure UnitTorus) :=
    ((a.continuous.sub b.continuous).pow 2).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have h₀ : Integrable (fun x => ‖f x‖^4 + ‖g x‖^4) (volume : Measure UnitTorus) := hf.add hg
  have h₁ := (hm.const_mul (H/D)).add (h₀.const_mul (D/H))
  rw [L2.inner_def]
  refine (norm_integral_le_of_norm_le h₁ ?_).trans_eq ?_
  · let u (m : C(UnitTorus,ℝ)) : C(UnitTorus,ℂ) :=
      ⟨fun x => (m x:ℂ),Complex.continuous_ofReal.comp m.continuous⟩
    rw [ContinuousLinearMap.sub_apply]
    filter_upwards [Lp.coeFn_sub (Screen.multiplication a g) (Screen.multiplication b g),
      torusMultiplication_coe (u a) g,torusMultiplication_coe (u b) g] with x hx hx₁ hx₂
    rw [hx,Pi.sub_apply]
    change ‖⟪f x,torusMultiplication (u a) g x - torusMultiplication (u b) g x⟫_ℂ‖ ≤ _
    rw [hx₁,hx₂,← sub_mul]
    apply (norm_inner_le_norm _ _).trans
    change ‖f x‖ * ‖((a x:ℂ) - (b x:ℂ)) * g x‖ ≤ _
    rw [norm_mul,← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs,
      mul_left_comm,← mul_assoc]
    exact young _ _ _ hd hh
  · change (∫ x, H/D * (a x-b x)^2 + D/H * (‖f x‖^4+‖g x‖^4)
        ∂(volume : Measure UnitTorus)) = _
    rw [integral_add (hm.const_mul _) (h₀.const_mul _),integral_const_mul,
      integral_const_mul,integral_add hf hg]
    rfl

theorem insert_pair_bound (M t : ℝ) (Φ : Operator) (a b : C(UnitTorus,ℝ))
    (f g : UnitTorusL2)
    (hf : Integrable (fun x => ‖Φ f x‖^4) (volume : Measure UnitTorus))
    (hg : Integrable (fun x => ‖Φ g x‖^4) (volume : Measure UnitTorus))
    {D H : ℝ} (hd : 0 < D) (hh : 0 < H) :
    |(⟪f,(Screen.correction M t Φ (Screen.multiplication a) -
        Screen.correction M t Φ (Screen.multiplication b)) g⟫_ℂ).re| ≤
      |M/t| * (H/D * maskEnergy a b + D/H * (fourth (Φ f) + fourth (Φ g))) := by
  rw [Screen.correction,Screen.correction,← smul_sub,← sub_mul,← mul_sub,
    ContinuousLinearMap.smul_apply,inner_smul_right,
    ContinuousLinearMap.mul_apply,ContinuousLinearMap.mul_apply,
    ContinuousLinearMap.adjoint_inner_right]
  apply (Complex.abs_re_le_norm _).trans
  rw [norm_mul,Complex.norm_real,Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_left (mask_pair_bound _ _ _ _ hf hg hd hh) (abs_nonneg _)

end Critical.Shield.Method
