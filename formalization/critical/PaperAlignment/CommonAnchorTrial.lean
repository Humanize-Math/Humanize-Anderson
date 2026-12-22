import PaperAlignment.CommonAnchorTop

/-! Two independent plans and screening methods at common input noise and parameters. -/
noncomputable section
namespace Critical.Shield.Reset
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter Set
open Alarm Alarm.Mass Method Method.MeanPath Method.Vary Trajectory.Body
open scoped FixedMass InnerProductSpace ComplexConjugate NNReal ENNReal
local instance commonAnchorTrialUnit : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 420000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {β N M K B J C n : ℝ} {q : Plan β} {m : Method q.setup}
  {a : Course (Space Ω) m} {i j : ℕ} {x : Trajectory.Body}

open Trajectory.FirstContact
variable {q' : Plan β} {m' : Method q'.setup}
variable {b : Course (Space Ω) m'} {n' t D η : ℝ} {y z : Contact (Space Ω) β}
  {u v : Space Ω → UnitTorusL2}




open RealAxis RealAxis.HeatSymbol
open Shield.Spatial (measuredResponse data)

namespace Reference
local notation "e₀" => torusOperatorMode 1 (0:Grid 4)
variable (p : Reference y) (p' : Reference z)

theorem response_bound (h : Solution a i t y) (z : Space Ω) :
    ‖measuredResponse p z‖ ≤ 4/β := by
  have ht := y.positive
  have he : Real.exp (-y.S) ≤ 1/(y.S+1) := by
    rw [Real.exp_neg,one_div]
    exact (inv_le_inv₀ (Real.exp_pos _) (by positivity)).mpr (Real.add_one_le_exp _)
  have hc : y.S ≤ 2*y.base := by
    rw [y.base_eq]
    have hu : 1/(y.S+1) ≤ 1-y.S/2 := by
      rw [div_le_iff₀ (by positivity)]
      nlinarith only [mul_le_of_le_one_right ht.le h.short]
    linarith only [he,hu]
  rw [measuredResponse,Shield.Spatial.data,map_smul,norm_smul,Complex.norm_real,Real.norm_of_nonneg
    (inv_nonneg.mpr y.base_pos.le)]
  refine (mul_le_mul_of_nonneg_left ((p.R z).le_opNorm _)
    (inv_nonneg.mpr y.base_pos.le)).trans ?_
  change y.base⁻¹ * (‖p.R z‖ * ‖e₀‖) ≤ 4/β
  rw [(torusOperatorMode_orthonormal 1).norm_eq_one,mul_one,
    inv_mul_le_iff₀ y.base_pos,← mul_div_assoc]
  refine (p.bound z).trans ?_
  rw [div_div_eq_mul_div]
  exact div_le_div_of_nonneg_right (by linarith only [hc]) y.pos.le

theorem trial (ω : Space Ω) (f : UnitTorusL2) (u : UnitTorusDomain) :
    2*(⟪f,(u:UnitTorusL2)⟫_ℂ).re - (⟪p.operator ω u,(u:UnitTorusL2)⟫_ℂ).re ≤
      (⟪f,p.R ω f⟫_ℂ).re := by
  let v : UnitTorusDomain := ⟨p.R ω f,(p.inverse ω).inDomain f⟩
  have he : p.operator ω v = f := (p.inverse ω).apply_inverse f
  have hs : ⟪p.operator ω u,(v:UnitTorusL2)⟫_ℂ = ⟪(u:UnitTorusL2),f⟫_ℂ := by
    rw [← he,operator,screened_apply,screened_apply,inner_add_left,inner_add_right,
      p.heat.sym_L,y.b.symmetric]
  have hc : (⟪(u:UnitTorusL2),f⟫_ℂ).re = (⟪f,(u:UnitTorusL2)⟫_ℂ).re := by
    rw [← inner_conj_symm,Complex.conj_re]
  have ht : 0 ≤ (⟪p.operator ω (v-u),((v-u:UnitTorusDomain):UnitTorusL2)⟫_ℂ).re :=
    (mul_nonneg (div_nonneg (half_pos y.pos).le y.positive.le) (sq_nonneg _)).trans (p.lower ω _)
  rw [map_sub,he,Submodule.coe_sub,inner_sub_left,inner_sub_right,inner_sub_right,
    hs,Complex.sub_re,Complex.sub_re,Complex.sub_re,hc] at ht
  change _ ≤ (⟪f,(v:UnitTorusL2)⟫_ℂ).re
  linarith

theorem response_charge (ω : Space Ω) (V : UnitTorusOperator) :
    y.base^2*(⟪measuredResponse p ω,V (measuredResponse p ω)⟫_ℂ).re =
      (⟪p.R ω e₀,V (p.R ω e₀)⟫_ℂ).re := by
  have hp := y.base_pos
  rw [measuredResponse,Shield.Spatial.data,map_smul,map_smul,inner_smul_left,inner_smul_right,Complex.conj_ofReal,
    Complex.re_ofReal_mul,Complex.re_ofReal_mul]
  field_simp
  ring

theorem upper (hp : p.heat = p'.heat) (he : y.a = z.a) (hs : y.s = z.s) (ω : Space Ω) :
    (⟪e₀,p.R ω e₀⟫_ℂ).re - (⟪e₀,p'.R ω e₀⟫_ℂ).re ≤
      y.base^2*((⟪measuredResponse p ω,z.b.V ω (measuredResponse p ω)⟫_ℂ).re -
        (⟪measuredResponse p ω,y.b.V ω (measuredResponse p ω)⟫_ℂ).re) := by
  let u : UnitTorusDomain := ⟨p.R ω e₀,(p.inverse ω).inDomain e₀⟩
  have hu : p.operator ω u = e₀ := (p.inverse ω).apply_inverse _
  have ht : p'.operator ω u = e₀ + z.b.V ω (u:UnitTorusL2) - y.b.V ω (u:UnitTorusL2) := by
    calc
      _ = p.operator ω u + z.b.V ω (u:UnitTorusL2) - y.b.V ω (u:UnitTorusL2) := by
        rw [operator,operator,screened_apply,screened_apply,Sample.apply,Sample.apply,y.principal,
          z.principal,he,hs,hp]
        abel
      _ = _ := by rw [hu]
  have h := p'.trial ω e₀ u
  rw [ht,inner_sub_left,inner_add_left,z.b.symm,y.b.symm,Complex.sub_re,Complex.add_re] at h
  rw [mul_sub,p.response_charge,p.response_charge]
  change 2*(⟪e₀,p.R ω e₀⟫_ℂ).re - ((⟪e₀,p.R ω e₀⟫_ℂ).re +
    (⟪p.R ω e₀,z.b.V ω (p.R ω e₀)⟫_ℂ).re -
    (⟪p.R ω e₀,y.b.V ω (p.R ω e₀)⟫_ℂ).re) ≤ _ at h
  linarith

def reading (w : Space Ω) : ℝ := ((⟪e₀,p.R w e₀⟫_ℂ).re - y.base)/y.base^2

theorem scalar_reading (w : Space Ω) : p.scalar w = y.S*p.reading w := by
  rw [scalar,reading]
  ring

theorem reading_integrable (P : ProbabilityMeasure Ω) : Integrable p.reading (supply P) := by
  have he : p.reading = fun w => y.S⁻¹*p.scalar w := by
    funext w
    rw [scalar_reading,inv_mul_cancel_left₀ y.positive.ne']
  rw [he]
  exact (p.scalar_integrable _).const_mul _

theorem compare (hp : p.heat = p'.heat) (he : y.a = z.a) (hs : y.s = z.s)
    (hy : Solution a i t y) (hz : Solution b j t z) (w : Space Ω) :
    p.reading w - p'.reading w ≤
      Energy b (measuredResponse p) j w - Energy a (measuredResponse p) i w := by
  have hb : y.base = z.base := by rw [Contact.base,Contact.base,Contact.S,Contact.S,hs]
  rw [reading,reading,←hb,←sub_div,sub_sub_sub_cancel_right,
    div_le_iff₀ (sq_pos_of_pos y.base_pos),mul_comm _ (y.base^2)]
  have hh := p.upper p' hp he hs w
  rw [hy.phase,hz.phase] at hh
  exact hh

end Reference
end Critical.Shield.Reset
