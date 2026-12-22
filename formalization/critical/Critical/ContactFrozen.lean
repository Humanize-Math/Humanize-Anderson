import Critical.ContactCriteria
import Critical.AlarmMassPotential

/-! Identification of the effective potential in the two conventions.
The short resolvent identity is used twice, once in each order. -/
noncomputable section
namespace Critical.Trajectory.FirstContact.Contact
open PAM4D FixedMass MeasureTheory Modes Readout RealAxis RealAxis.HeatSymbol Stay
open scoped FixedMass InnerProductSpace ComplexConjugate
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 320000

theorem outer_legs (a : HeatSymbol) (s : ℝ) :
    a.F s * a.shortGreen s = a.halfHeat s ∧ a.shortGreen s * a.F s = a.halfHeat s := by
  constructor
  · ext f : 1
    apply (torusOperatorFourierBasis 1).repr.injective
    ext k
    rw [ContinuousLinearMap.mul_apply,F,torusFourierMultiplier_repr,
      shortGreen,torusFourierMultiplier_repr,halfHeat,torusFourierMultiplier_repr,← mul_assoc,
      ← Complex.ofReal_mul,bridge,div_mul_cancel₀ _ (cutoffGreenSymbol_pos (time_pos _) (a.pos _)).ne']
  · ext f : 1
    apply (torusOperatorFourierBasis 1).repr.injective
    ext k
    rw [ContinuousLinearMap.mul_apply,shortGreen,torusFourierMultiplier_repr,
      F,torusFourierMultiplier_repr,halfHeat,torusFourierMultiplier_repr,← mul_assoc,
      ← Complex.ofReal_mul,bridge,mul_div_cancel₀ _ (cutoffGreenSymbol_pos (time_pos _) (a.pos _)).ne']

theorem screened_expansion {A B : Readout.Hamiltonian} {R K U : UnitTorusOperator}
    (hk : IsDomainInverse B K) (hr : IsDomainInverse A R)
    (hu : ∀ u, A u = B u + U (u:UnitTorusL2)) :
    R-K = K * (-U + U*R*U) * K := by
  have h₁ := inverse_step (H := U) hk hr hu
  have h₂ := inverse_step (H := -U) hr hk (fun u => by
    rw [hu,ContinuousLinearMap.neg_apply,add_neg_cancel_right])
  rw [mul_neg,neg_mul] at h₂
  calc
    R-K = -(K*U*R) := (neg_sub _ _).symm.trans (congrArg Neg.neg h₁)
    _ = -(K*U*(K-R*U*K)) := by
      have he : K-R*U*K = R := by
        have h₃ : R*U*K = K-R := by rw [← neg_inj,← h₂,neg_sub]
        rw [h₃,sub_sub_cancel]
      rw [he]
    _ = _ := by noncomm_ring

variable {Ω : Type*} [MeasurableSpace Ω] {δ : ℝ} (y : Contact Ω δ)

def field (ω : Ω) := -y.b.V ω + y.b.V ω * y.G ω * y.b.V ω

theorem frozen_free : IsDomainInverse (y.a.screened y.s y.a.D) (y.a.shortGreen y.s) := by
  have hh : IsDomainInverse y.a.D y.b.ref.G := y.principal ▸ y.b.ref.inv
  have he := Shield.Alarm.Mass.inverse y.a hh (t := y.S)
  have hc : Screen.corr y.a y.S = y.a.L y.s := by
    rw [S,time,Screen.corr_radius y.a (Real.exp_pos _),Real.log_exp,neg_neg]
  have hg : Shield.Alarm.Mass.green y.a y.S = y.a.shortGreen y.s := by
    rw [Shield.Alarm.Mass.green,S,time,Real.sqrt_sq (Real.exp_pos _).le,Real.log_exp,neg_neg]
  rw [hc,hg] at he
  exact he

theorem screened_add (ω : Ω) (u : UnitTorusDomain) :
    y.T ω u = y.a.screened y.s y.a.D u + y.b.V ω u := by
  rw [T,screened_apply,Sample.apply,y.principal,screened_apply,add_right_comm]

theorem field_eq (ω : Ω) :
    effectivePotential (y.a.shortGreen y.s) (-(y.b.V ω)) = y.field ω :=
  (Shield.Alarm.Mass.frozen y.frozen_free (y.inverse ω) (y.screened_add ω)).2

theorem factor (ω : Ω) :
    potential y.d y.S ω = (y.S : ℂ) • (y.P * y.field ω * y.P) := by
  have he : y.G ω - y.a.shortGreen y.s = y.a.shortGreen y.s * y.field ω * y.a.shortGreen y.s :=
    screened_expansion y.frozen_free (y.inverse ω) (y.screened_add ω)
  obtain ⟨hl,hr⟩ := outer_legs y.a y.s
  change (-(y.S:ℂ)) • (-(y.a.F y.s * (y.G ω - y.a.shortGreen y.s) * y.a.F y.s)) = _
  rw [he,neg_smul,smul_neg,neg_neg,← mul_assoc,← mul_assoc,hl,
    mul_assoc _ (y.a.shortGreen y.s) _,hr]
  rfl

end Critical.Trajectory.FirstContact.Contact
