import Critical.MaskedDamping

/-! A change of scalar damping on either side of the trace ideal.
For σ in (0,1] the factor is exactly 1/σ on each side. -/
noncomputable section
namespace Critical.Modes.Sample
open PAM4D FixedMass Readout MeasureTheory
open scoped FixedMass InnerProductSpace
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 480000
variable {Ω : Type*} [MeasurableSpace Ω] (b d : Sample Ω) {σ : ℝ} (ω : Ω)

def adjust (σ : ℝ) (ω : Ω) : Operator :=
  1 + (Complex.I*((σ:ℂ)-1)) • b.atDamping σ ω

theorem adjust_bound (hσ : 0 < σ) (hu : σ ≤ 1) :
    ‖b.adjust σ ω‖ ≤ σ⁻¹ := by
  refine (norm_add_le (1:Operator) _).trans ?_
  have ho : ‖(1:Operator)‖ ≤ 1 := ContinuousLinearMap.opNorm_le_bound _ zero_le_one
    fun f => by rw [ContinuousLinearMap.one_apply,one_mul]
  refine (add_le_add ho (norm_smul_le (Complex.I*((σ:ℂ)-1)) (b.atDamping σ ω))).trans ?_
  rw [norm_mul,Complex.norm_I,one_mul,
    ← Complex.ofReal_one,← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs,
    abs_of_nonpos (sub_nonpos.mpr hu)]
  refine (add_le_add le_rfl (mul_le_mul_of_nonneg_left (b.atDamping_norm σ hσ ω)
    (by linarith only [hu]))).trans_eq ?_
  field_simp

theorem adjust_equation (u : UnitTorusDomain) (σ : ℝ) :
    RealAxis.damp (b.A ω) (Complex.I*(1:ℂ)) u =
      RealAxis.damp (b.A ω) (Complex.I*(σ:ℂ)) u +
      (Complex.I*((σ:ℂ)-1)) • (u : UnitTorusL2) := by
  change b.A ω u - (Complex.I*(1:ℂ)) • (u:UnitTorusL2) =
    b.A ω u - (Complex.I*(σ:ℂ)) • (u:UnitTorusL2) + _
  rw [mul_sub,sub_smul]
  abel

theorem adjust_left (hσ : 0 < σ) :
    b.adjust σ ω * b.damped ω = b.atDamping σ ω := by
  have ha := b.atDamping_spec 1 zero_lt_one ω
  rw [Complex.ofReal_one,atDamping_one] at ha
  have hb := b.atDamping_spec σ hσ ω
  refine ContinuousLinearMap.ext fun f => ?_
  have h := b.adjust_equation ω ⟨_,ha.inDomain f⟩ σ
  rw [ha.apply_inverse] at h
  change b.damped ω f + (Complex.I*((σ:ℂ)-1)) • b.atDamping σ ω (b.damped ω f) = _
  conv_rhs => rw [h,map_add,hb.inverse_apply,map_smul]

theorem adjust_right (hσ : 0 < σ) :
    b.damped ω * b.adjust σ ω = b.atDamping σ ω := by
  have ha := b.atDamping_spec 1 zero_lt_one ω
  rw [Complex.ofReal_one,atDamping_one] at ha
  have hb := b.atDamping_spec σ hσ ω
  refine ContinuousLinearMap.ext fun f => ?_
  have h := b.adjust_equation ω ⟨_,hb.inDomain f⟩ σ
  rw [hb.apply_inverse] at h
  change b.damped ω (f + (Complex.I*((σ:ℂ)-1)) • b.atDamping σ ω f) = _
  rw [← h,ha.inverse_apply]

theorem change_damping (hσ : 0 < σ) (hu : σ ≤ 1) (h : b.ref.D = d.ref.D)
    (hm : Nuclear (b.damped ω - d.damped ω)) :
    nuc (b.atDamping σ ω - d.atDamping σ ω) ≤ σ⁻¹^2*nuc (b.damped ω - d.damped ω) := by
  have hh : b.atDamping σ ω - d.atDamping σ ω =
      b.adjust σ ω * (b.damped ω - d.damped ω) * d.adjust σ ω := by
    have he := b.atDamping_sub d 1 zero_lt_one h ω
    rw [atDamping_one,atDamping_one] at he
    rw [he,b.atDamping_sub d σ hσ h ω,← mul_assoc,← mul_assoc,b.adjust_left ω hσ,
      mul_assoc _ (d.damped ω),d.adjust_right ω hσ]
  rw [hh]
  refine (nuc_sandwich_le hm _ _).trans ?_
  refine (mul_le_mul (mul_le_mul_of_nonneg_right (b.adjust_bound ω hσ hu) hm.nonneg)
    (d.adjust_bound ω hσ hu) (norm_nonneg _) (mul_nonneg (by positivity) hm.nonneg)).trans_eq ?_
  ring

end Critical.Modes.Sample
