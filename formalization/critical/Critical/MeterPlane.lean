import Critical.ResetVariational
import Critical.ClockProfileModes

/-! Compare an individual Fourier diagonal on two schedules. Normalizing
the response by the heat time keeps the spatial estimates independent
of the Fourier index. -/
noncomputable section
namespace Critical.Trajectory.FirstContact.Contact
open PAM4D FixedMass MeasureTheory Modes Readout RealAxis RealAxis.HeatSymbol Filter Topology
open scoped FixedMass InnerProductSpace ComplexConjugate
local instance planeModeFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 460000

variable {Ω : Type} [MeasurableSpace Ω] {δ ε t x u g L : ℝ} {G₀ : KineticMatrix}
  (y z : Contact Ω δ)



variable (k : Grid 4)
local notation "ek" => torusOperatorMode 1 k
open TwoLoop.Physical

def plane (ω : Ω) := ((y.S⁻¹:ℝ):ℂ) • (y.G ω ek)

theorem plane_meas : Measurable (y.plane k) :=
  measurable_const.smul (y.measurable.apply_continuousLinearMap ek)

theorem plane_charge (ω : Ω) (V : Op) :
    y.S^2*(⟪(y.plane k) ω,V ((y.plane k) ω)⟫_ℂ).re =
      (⟪y.G ω ek,V (y.G ω ek)⟫_ℂ).re := by
  have hp := y.positive
  rw [plane,map_smul,inner_smul_left,inner_smul_right,Complex.conj_ofReal,
    Complex.re_ofReal_mul,Complex.re_ofReal_mul]
  field_simp
  ring


theorem plane_bound (ω : Ω) : ‖y.plane k ω‖ ≤ 1/δ := by
  rw [plane,norm_smul,Complex.norm_real,Real.norm_of_nonneg (inv_nonneg.mpr y.positive.le)]
  refine (mul_le_mul_of_nonneg_left ((y.G ω).le_opNorm _) (inv_nonneg.mpr y.positive.le)).trans ?_
  rw [(torusOperatorMode_orthonormal 1).norm_eq_one,mul_one,inv_mul_le_iff₀ y.positive,
    ← mul_div_assoc,mul_one]
  exact (y.solve ω).choose_spec.2

def planeBase := cutoffGreenSymbol y.S (y.a.ω k)

theorem plane_pos : 0 < y.planeBase k := cutoffGreenSymbol_pos y.positive (y.a.pos k)

theorem plane_lower (h : y.S*y.a.ω k ≤ 1) : y.S ≤ 2*y.planeBase k := by
  have hp := y.a.pos k
  have ht := mul_pos y.positive hp
  have h₁ : freeHeatSymbol y.S (y.a.ω k) ≤ 1/(y.S*y.a.ω k+1) := by
    rw [freeHeatSymbol,neg_mul,Real.exp_neg,one_div]
    exact (inv_le_inv₀ (Real.exp_pos _) (by positivity)).mpr (Real.add_one_le_exp _)
  have he : 1/(y.S*y.a.ω k+1) ≤ 1-(y.S*y.a.ω k)/2 := by
    rw [div_le_iff₀ (by positivity)]
    nlinarith only [mul_le_of_le_one_right ht.le h]
  rw [planeBase,cutoffGreenSymbol,← mul_div_assoc,le_div_iff₀ hp]
  linarith only [h₁,he]

theorem plane_identity (z : Ω) :
    (⟪ek,y.G z ek⟫_ℂ).re - (y.planeBase k) =
    (y.planeBase k)^2 * obs k (y.field z) := by
  have he : y.G z - y.a.shortGreen y.s =
      y.a.shortGreen y.s * y.field z * y.a.shortGreen y.s :=
    screened_expansion y.frozen_free (y.inverse z) (y.screened_add z)
  have hh := congrArg (fun A : Op => (⟪ek,A ek⟫_ℂ).re) he
  have h₀ : ⟪ek,ek⟫_ℂ = 1 := by
    rw [inner_self_eq_norm_sq_to_K,(torusOperatorMode_orthonormal 1).norm_eq_one]
    norm_num
  simp only [ContinuousLinearMap.sub_apply,ContinuousLinearMap.mul_apply,inner_sub_right,
    ← y.a.sym_short,shortGreen_mode,map_smul,inner_smul_left,inner_smul_right,
    h₀,Complex.conj_ofReal,Complex.sub_re,mul_one,Complex.mul_re,Complex.ofReal_re,
    Complex.ofReal_im,zero_mul,sub_zero] at hh
  rw [sq,mul_assoc]
  exact hh


theorem plane_upper (ha : y.a = z.a) (hs : y.s = z.s)
    (ω : Ω) :
    y.planeBase k ^ 2 * (obs k (y.field ω) - obs k (z.field ω)) ≤ y.S^2 * (
    (⟪y.plane k ω,z.b.V ω (y.plane k ω)⟫_ℂ).re -
    (⟪y.plane k ω,y.b.V ω (y.plane k ω)⟫_ℂ).re) := by
  let u : UnitTorusDomain := ⟨y.G ω ek,(y.inverse ω).inDomain ek⟩
  have hu : y.T ω u = ek := (y.inverse ω).apply_inverse _
  have ht : z.T ω u = ek + z.b.V ω (u:UnitTorusL2) - y.b.V ω (u:UnitTorusL2) := by
    calc
      _ = y.T ω u + z.b.V ω (u:UnitTorusL2) - y.b.V ω (u:UnitTorusL2) := by
        rw [T,T,screened_apply,screened_apply,Sample.apply,Sample.apply,y.principal,
          z.principal,ha,hs]
        abel
      _ = _ := by rw [hu]
  have h := z.trial ω ek u
  rw [ht,inner_sub_left,inner_add_left,z.b.symm,y.b.symm,Complex.sub_re,Complex.add_re] at h
  have hb : y.planeBase k = z.planeBase k := by rw [planeBase,planeBase,S,S,hs,ha]
  rw [mul_sub,mul_sub,← y.plane_identity k,y.plane_charge k,y.plane_charge k,hb,← z.plane_identity k]
  change 2*(⟪ek,y.G ω ek⟫_ℂ).re - ((⟪ek,y.G ω ek⟫_ℂ).re +
    (⟪y.G ω ek,z.b.V ω (y.G ω ek)⟫_ℂ).re -
    (⟪y.G ω ek,y.b.V ω (y.G ω ek)⟫_ℂ).re) ≤ _ at h
  linarith

end Critical.Trajectory.FirstContact.Contact
