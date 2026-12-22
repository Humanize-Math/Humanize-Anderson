import Critical.ResetContact

/-! The fixed-reference measurement is unscaled. Compare the
physical inverses directly, without estimating the differentiated
heat symbol or changing the law. -/
noncomputable section
namespace Critical.Trajectory.FirstContact.Contact
open PAM4D FixedMass MeasureTheory Modes Readout RealAxis RealAxis.HeatSymbol Filter Topology
open scoped FixedMass InnerProductSpace ComplexConjugate
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 460000

variable {Ω : Type} [MeasurableSpace Ω] {δ ε t x u g L : ℝ} {G₀ : KineticMatrix}
  (y z : Contact Ω δ)


local notation "e₀" => torusOperatorMode 1 (0:Grid 4)



theorem fixed_positive (h : Screen.Near y.a δ) (hd : δ ≤ 1) (z : Ω)
    (u : UnitTorusDomain) :
    0 ≤ (⟪y.fixedOp z u,(u:UnitTorusL2)⟫_ℂ).re := by
  have hh : δ/y.S*‖(u:UnitTorusL2)‖^2 ≤
      (⟪y.b.A z u,(u:UnitTorusL2)⟫_ℂ).re +
      (⟪Screen.corr y.a y.S (u:UnitTorusL2),(u:UnitTorusL2)⟫_ℂ).re := by
    have hg := y.gap z u
    rw [screened_apply,inner_add_left,Complex.add_re] at hg
    rw [y.corr_eq,div_mul_eq_mul_div,div_le_iff₀ y.positive,mul_comm _ y.S]
    exact hg
  have hh' := h.half y.pos hd y.positive _ hh
  rw [← Screen.corr_iso y.positive,y.corr_eq,div_mul_eq_mul_div,div_le_iff₀ y.positive,
    mul_comm _ y.S] at hh'
  refine nonneg_of_mul_nonneg_right ?_ y.positive
  change 0 ≤ y.S * (⟪Screen.iso.screened y.s (y.b.A z) u,(u:UnitTorusL2)⟫_ℂ).re
  rw [screened_apply,inner_add_left,Complex.add_re]
  exact (mul_nonneg (half_pos y.pos).le (sq_nonneg _)).trans hh'

variable (ha : Screen.Near y.a δ) (hd : δ ≤ 1)

include ha hd in
theorem fixed_trial (ω : Ω) (f : UnitTorusL2) (u : UnitTorusDomain) :
    2*(⟪f,(u:UnitTorusL2)⟫_ℂ).re - (⟪y.fixedOp ω u,(u:UnitTorusL2)⟫_ℂ).re ≤
      (⟪f,y.fixedG ω f⟫_ℂ).re := by
  let v : UnitTorusDomain := ⟨y.fixedG ω f,(y.fixed_spec ha hd ω).1.inDomain f⟩
  have he : y.fixedOp ω v = f := (y.fixed_spec ha hd ω).1.apply_inverse f
  have hs : ⟪y.fixedOp ω u,(v:UnitTorusL2)⟫_ℂ = ⟪(u:UnitTorusL2),f⟫_ℂ := by
    rw [← he,fixedOp,screened_apply,screened_apply,inner_add_left,inner_add_right,
      Screen.iso.sym_L,y.b.symmetric]
  have hc : (⟪(u:UnitTorusL2),f⟫_ℂ).re = (⟪f,(u:UnitTorusL2)⟫_ℂ).re := by
    rw [← inner_conj_symm,Complex.conj_re]
  have ht : 0 ≤ (⟪y.fixedOp ω (v-u),((v-u:UnitTorusDomain):UnitTorusL2)⟫_ℂ).re :=
    y.fixed_positive ha hd ω _
  rw [map_sub,he,Submodule.coe_sub,inner_sub_left,inner_sub_right,inner_sub_right,
    hs,Complex.sub_re,Complex.sub_re,Complex.sub_re,hc] at ht
  change _ ≤ (⟪f,(v:UnitTorusL2)⟫_ℂ).re
  linarith

def fixedResponse (ω : Ω) := ((y.base⁻¹:ℝ):ℂ) • (y.fixedG ω e₀)

include ha hd in
theorem fixedResponse_meas : Measurable y.fixedResponse :=
  measurable_const.smul ((y.fixed_measurable ha hd).apply_continuousLinearMap e₀)

theorem fixedResponse_charge (ω : Ω) (V : Op) :
    y.base^2*(⟪y.fixedResponse ω,V (y.fixedResponse ω)⟫_ℂ).re =
      (⟪y.fixedG ω e₀,V (y.fixedG ω e₀)⟫_ℂ).re := by
  have hp := y.base_pos
  rw [fixedResponse,map_smul,inner_smul_left,inner_smul_right,Complex.conj_ofReal,
    Complex.re_ofReal_mul,Complex.re_ofReal_mul]
  field_simp
  ring


include ha hd in
theorem fixed_upper (he : y.a = z.a) (hs : y.s = z.s) (ω : Ω) :
    (⟪e₀,y.fixedG ω e₀⟫_ℂ).re - (⟪e₀,z.fixedG ω e₀⟫_ℂ).re ≤
      y.base^2*((⟪y.fixedResponse ω,z.b.V ω (y.fixedResponse ω)⟫_ℂ).re -
        (⟪y.fixedResponse ω,y.b.V ω (y.fixedResponse ω)⟫_ℂ).re) := by
  let u : UnitTorusDomain := ⟨y.fixedG ω e₀,(y.fixed_spec ha hd ω).1.inDomain e₀⟩
  have hu : y.fixedOp ω u = e₀ := (y.fixed_spec ha hd ω).1.apply_inverse _
  have ht : z.fixedOp ω u = e₀ + z.b.V ω (u:UnitTorusL2) - y.b.V ω (u:UnitTorusL2) := by
    calc
      _ = y.fixedOp ω u + z.b.V ω (u:UnitTorusL2) - y.b.V ω (u:UnitTorusL2) := by
        rw [fixedOp,fixedOp,screened_apply,screened_apply,Sample.apply,Sample.apply,y.principal,
          z.principal,he,hs]
        abel
      _ = _ := by rw [hu]
  have h := z.fixed_trial (he ▸ ha) hd ω e₀ u
  rw [ht,inner_sub_left,inner_add_left,z.b.symm,y.b.symm,Complex.sub_re,Complex.add_re] at h
  rw [mul_sub,y.fixedResponse_charge,y.fixedResponse_charge]
  change 2*(⟪e₀,y.fixedG ω e₀⟫_ℂ).re - ((⟪e₀,y.fixedG ω e₀⟫_ℂ).re +
    (⟪y.fixedG ω e₀,z.b.V ω (y.fixedG ω e₀)⟫_ℂ).re -
    (⟪y.fixedG ω e₀,y.b.V ω (y.fixedG ω e₀)⟫_ℂ).re) ≤ _ at h
  linarith

end Critical.Trajectory.FirstContact.Contact
