import Critical.RadialCompareExpansion

/-! A one-sided variational form of the comparison at equal physical
parameters. Only the positive insertions of the second schedule are
charged, on the solution for the first schedule. -/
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


theorem trial (ω : Ω) (f : UnitTorusL2) (u : UnitTorusDomain) :
    2*(⟪f,(u:UnitTorusL2)⟫_ℂ).re - (⟪y.T ω u,(u:UnitTorusL2)⟫_ℂ).re ≤
      (⟪f,y.G ω f⟫_ℂ).re := by
  let v : UnitTorusDomain := ⟨y.G ω f,(y.inverse ω).inDomain f⟩
  have he : y.T ω v = f := (y.inverse ω).apply_inverse f
  have hs : ⟪y.T ω u,(v:UnitTorusL2)⟫_ℂ = ⟪(u:UnitTorusL2),f⟫_ℂ := by
    rw [← he,T,screened_apply,screened_apply,inner_add_left,inner_add_right,
      y.a.sym_L,y.b.symmetric]
  have hc : (⟪(u:UnitTorusL2),f⟫_ℂ).re = (⟪f,(u:UnitTorusL2)⟫_ℂ).re := by
    rw [← inner_conj_symm,Complex.conj_re]
  have ht : 0 ≤ (⟪y.T ω (v-u),((v-u:UnitTorusDomain):UnitTorusL2)⟫_ℂ).re :=
    nonneg_of_mul_nonneg_right
      ((mul_nonneg y.pos.le (sq_nonneg _)).trans (y.gap ω (v-u))) y.positive
  rw [map_sub,he,Submodule.coe_sub,inner_sub_left,inner_sub_right,inner_sub_right,
    hs,Complex.sub_re,Complex.sub_re,Complex.sub_re,hc] at ht
  change _ ≤ (⟪f,(v:UnitTorusL2)⟫_ℂ).re
  linarith

def response (ω : Ω) := ((y.base⁻¹:ℝ):ℂ) • (y.G ω e₀)

theorem response_meas : Measurable y.response :=
  measurable_const.smul (y.measurable.apply_continuousLinearMap e₀)

theorem response_charge (ω : Ω) (V : Op) :
    y.base^2*(⟪y.response ω,V (y.response ω)⟫_ℂ).re =
      (⟪y.G ω e₀,V (y.G ω e₀)⟫_ℂ).re := by
  have hp := y.base_pos
  rw [response,map_smul,inner_smul_left,inner_smul_right,Complex.conj_ofReal,
    Complex.re_ofReal_mul,Complex.re_ofReal_mul]
  field_simp
  ring

theorem upper_price (ha : y.a = z.a) (hs : y.s = z.s) (hz : y.a.ω 0 = 1)
    (ω : Ω) :
    Shield.Alarm.Kernel.constant y.field ω - Shield.Alarm.Kernel.constant z.field ω ≤
    (⟪y.response ω,z.b.V ω (y.response ω)⟫_ℂ).re -
    (⟪y.response ω,y.b.V ω (y.response ω)⟫_ℂ).re := by
  let u : UnitTorusDomain := ⟨y.G ω e₀,(y.inverse ω).inDomain e₀⟩
  have hu : y.T ω u = e₀ := (y.inverse ω).apply_inverse _
  have ht : z.T ω u = e₀ + z.b.V ω (u:UnitTorusL2) - y.b.V ω (u:UnitTorusL2) := by
    calc
      _ = y.T ω u + z.b.V ω (u:UnitTorusL2) - y.b.V ω (u:UnitTorusL2) := by
        rw [T,T,screened_apply,screened_apply,Sample.apply,Sample.apply,y.principal,
          z.principal,ha,hs]
        abel
      _ = _ := by rw [hu]
  have h := z.trial ω e₀ u
  rw [ht,inner_sub_left,inner_add_left,z.b.symm,y.b.symm,Complex.sub_re,Complex.add_re] at h
  have hb : y.base = z.base := by rw [base,base,S,S,hs]
  apply le_of_mul_le_mul_left _ (sq_pos_of_pos y.base_pos)
  rw [mul_sub,mul_sub,
    ← y.scalar_moving hz,y.response_charge,y.response_charge,hb,← z.scalar_moving (ha ▸ hz)]
  change 2*(⟪e₀,y.G ω e₀⟫_ℂ).re - ((⟪e₀,y.G ω e₀⟫_ℂ).re +
    (⟪y.G ω e₀,z.b.V ω (y.G ω e₀)⟫_ℂ).re -
    (⟪y.G ω e₀,y.b.V ω (y.G ω e₀)⟫_ℂ).re) ≤ _ at h
  linarith

end Critical.Trajectory.FirstContact.Contact
