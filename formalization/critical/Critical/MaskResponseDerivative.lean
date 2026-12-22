import Critical.MaskResponse

/-! Fréchet response in the full real Banach space of bounded complex
operators. Completing the square controls the error at second order. -/
noncomputable section
namespace Critical.Shield.Local
open FixedMass PAM4D MeasureTheory Filter Readout Asymptotics
open scoped FixedMass InnerProductSpace Topology ComplexConjugate Asymptotics
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 520000

def variationForm (t : ℝ) (v : UnitTorusL2) : UnitTorusOperator →L[ℝ] ℝ := by
  let f : UnitTorusOperator →ₗ[ℝ] ℝ := {
    toFun := fun V => -quad V v/t
    map_add' := by
      intro U V
      simp only [quad,ContinuousLinearMap.add_apply,inner_add_left,Complex.add_re]
      ring
    map_smul' := by
      intro r V
      change -quad (r • V) v/t = r * (-quad V v/t)
      rw [quad,quad,ContinuousLinearMap.smul_apply,← Complex.coe_smul,inner_smul_left,
        Complex.conj_ofReal,Complex.re_ofReal_mul]
      ring }
  refine f.mkContinuous (‖v‖^2/|t|) (fun V => ?_)
  change ‖-quad V v/t‖ ≤ _
  rw [Real.norm_eq_abs,abs_div,abs_neg]
  exact (div_le_div_of_nonneg_right (quad_bound V v) (abs_nonneg t)).trans_eq (by ring)

theorem variationForm_apply (t : ℝ) (v : UnitTorusL2) (V : UnitTorusOperator) :
    variationForm t v V = -quad V v/t := rfl

private theorem completion {c d : ℝ} (hc : 0 < c) (hd : d ≤ c/2) (x v : ℝ) :
    d*x*(x+2*v) - c*x^2 ≤ 2/c*v^2*d^2 := by
  apply le_of_mul_le_mul_left _ hc
  rw [show c*(2/c*v^2*d^2) = 2*v^2*d^2 by field_simp]
  nlinarith only [sq_nonneg (c*x-2*d*v),
    mul_le_mul_of_nonneg_left hd (show 0 ≤ c*x^2 by positivity)]

variable {a : RealAxis.HeatSymbol} {A : Hamiltonian} {t δ : ℝ}
  {S : Set UnitTorus} {p v : UnitTorusL2}

theorem Optimizer.remainder (h : Optimizer a A t S p v)
    (ht : 0 < t) (hd : 0 < δ) (hg : Screen.Lower a (Screen.form A) t δ)
    {V : UnitTorusOperator} (hV : ‖V‖ ≤ δ/(4*t)) :
    |reading a (shift A V) t S p - reading a A t S p - variationForm t v V| ≤
      (4/δ * ‖v‖^2) * ‖V‖^2 := by
  let c := δ/t/2
  have hc : 0 < c := by unfold c; positivity
  have h₁ : ‖V‖ ≤ c/2 := hV.trans_eq (by unfold c; ring)
  have h₂ : ‖V‖ ≤ δ/(2*t) :=
    (h₁.trans (half_le_self hc.le)).trans_eq (by unfold c; ring)
  have hl := h.compare V (Local.bounded S p ht (half_pos hd) (shift_lower ht hg h₂))
  have hu : value a (shift A V) t S p ≤
      value a A t S p - quad V v + 2/c*‖v‖^2*‖V‖^2 := by
    refine csSup_le ⟨0,zero a (shift A V) t S p⟩ ?_
    rintro _ ⟨u,hu,rfl⟩
    rw [trial_shift]
    let x := dist (u:UnitTorusL2) v
    have hg₀ : c*x^2 ≤ value a A t S p-trial a A t p u := by
      unfold c x
      linarith only [h.distance ht hd hg hu]
    have hq : -(‖V‖*x*(x+2*‖v‖)) ≤ quad V (u:UnitTorusL2)-quad V v :=
      (abs_le.mp (quad_diff V _ _)).1
    linarith only [hg₀,hq,completion hc h₁ x ‖v‖]
  rw [reading,reading,variationForm_apply,← sub_div,← sub_div,
    abs_of_nonneg (div_nonneg (by linarith only [hl]) ht.le)]
  calc
    _ ≤ (2/c*‖v‖^2*‖V‖^2)/t := div_le_div_of_nonneg_right (by linarith only [hu]) ht.le
    _ = _ := by unfold c; field_simp; ring

theorem Optimizer.derivative (h : Optimizer a A t S p v)
    (ht : 0 < t) (hd : 0 < δ) (hg : Screen.Lower a (Screen.form A) t δ) :
    HasFDerivAt (fun V => reading a (shift A V) t S p) (variationForm t v) 0 := by
  apply hasFDerivAt_iff_isLittleO_nhds_zero.mpr
  refine IsBigO.trans_isLittleO ?_ (isLittleO_norm_pow_id one_lt_two)
  refine isBigO_iff.mpr ⟨4/δ*‖v‖^2,?_⟩
  filter_upwards [Metric.ball_mem_nhds (0:UnitTorusOperator) (show 0 < δ/(4*t) by positivity)]
    with V hV
  rw [Metric.mem_ball,dist_zero_right] at hV
  simp only [zero_add,shift_zero,Real.norm_eq_abs,abs_of_nonneg (sq_nonneg ‖V‖)]
  exact h.remainder ht hd hg hV.le

theorem reading_derivative (S : Set UnitTorus) (p : UnitTorusL2)
    (ht : 0 < t) (hd : 0 < δ) (hg : Screen.Lower a (Screen.form A) t δ) :
    HasFDerivAt (fun V => reading a (shift A V) t S p)
      (variationForm t (dirichlet S ht hd hg p)) 0 :=
  (dirichlet_spec S ht hd hg p).derivative ht hd hg

theorem reading_derivative_bound (S : Set UnitTorus) (p : UnitTorusL2)
    (ht : 0 < t) (hd : 0 < δ) (hg : Screen.Lower a (Screen.form A) t δ) :
    ‖variationForm t (dirichlet S ht hd hg p)‖ ≤ t*‖p‖^2/δ^2 := by
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro V
  rw [variationForm_apply,Real.norm_eq_abs,abs_div,abs_neg,abs_of_pos ht]
  refine (div_le_div_of_nonneg_right ((quad_bound V _).trans (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (norm_nonneg _) ((dirichlet_spec S ht hd hg p).norm_le ht hd hg) 2)
    (norm_nonneg _))) ht.le).trans_eq ?_
  field_simp; ring

end Critical.Shield.Local

