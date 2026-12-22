import Critical.JointFeedback
import Critical.JointGate

noncomputable section
namespace Critical.Shield.Method
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter Set Collar
open scoped FixedMass ComplexConjugate InnerProductSpace Topology ContinuousMap
local instance transitPairingInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 470000
local notation "ν₀" => (volume : Measure UnitTorus)


variable (F G : ℕ → C(UnitTorus,ℝ)) (k : ℕ) {Y M t : ℝ}

theorem mask_pair_charge (f g : UnitTorusL2) (hy : ∀ x, |F k x - G k x| ≤ Y) :
    ‖⟪f,(Screen.multiplication (F k) - Screen.multiplication (G k)) g⟫_ℂ‖ ≤
      Y * (charge F G k f + charge F G k g) := by
  let E := activeUnion F G k
  let I (u : UnitTorusL2) := E.indicator (fun x => ‖u x‖^2)
  have hi (u : UnitTorusL2) : Integrable (I u) ν₀ :=
    (Lp.memLp u).norm.integrable_sq.indicator (measurable_union F G k)
  rw [L2.inner_def]
  refine (norm_integral_le_of_norm_le (((hi f).add (hi g)).const_mul Y) ?_).trans_eq ?_
  · let a := F k
    let b := G k
    let u (m : C(UnitTorus,ℝ)) : C(UnitTorus,ℂ) :=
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
    change |F k x - G k x| * ‖f x‖ * ‖g x‖ ≤ Y * (I f x + I g x)
    by_cases h : x ∈ E
    · simp only [I,indicator_of_mem h]
      rw [mul_assoc]
      refine mul_le_mul (hy x) ?_ (by positivity) ((abs_nonneg _).trans (hy x))
      nlinarith only [sq_nonneg (‖f x‖-‖g x‖),sq_nonneg ‖f x‖,sq_nonneg ‖g x‖]
    have ha : F k x = 0 := Classical.byContradiction fun hp => h (Or.inl hp)
    have hb : G k x = 0 := Classical.byContradiction fun hp => h (Or.inr hp)
    simp [ha,hb,I,h]
  change (∫ x, Y * (I f x + I g x) ∂ν₀) = _
  rw [integral_const_mul,integral_add (hi f) (hi g)]
  rfl

theorem insert_pair_charge (Φ : Operator) (f g : UnitTorusL2)
    (ht : 0 < t) (hM : 0 ≤ M) (hy : ∀ x, |F k x - G k x| ≤ t * Y) :
    |(⟪f,(Screen.correction M t Φ (Screen.multiplication (F k)) -
        Screen.correction M t Φ (Screen.multiplication (G k))) g⟫_ℂ).re| ≤
      M * Y * (charge F G k (Φ f) + charge F G k (Φ g)) := by
  rw [Screen.correction,Screen.correction,← smul_sub,← sub_mul,← mul_sub,
    ContinuousLinearMap.smul_apply,inner_smul_right,
    ContinuousLinearMap.mul_apply,ContinuousLinearMap.mul_apply,
    ContinuousLinearMap.adjoint_inner_right]
  apply (Complex.abs_re_le_norm _).trans
  rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (div_nonneg hM ht.le)]
  refine (mul_le_mul_of_nonneg_left (mask_pair_charge _ _ _ _ _ hy)
    (div_nonneg hM ht.le)).trans_eq ?_
  field_simp
  ring

end Critical.Shield.Method
