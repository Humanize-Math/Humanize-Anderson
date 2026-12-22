import Critical.BornTrial
import Critical.BornIdentity

/-! The two inverse identities on the contact domain turn the
exact error of a matrix element into the defect of a trial vector. -/
noncomputable section
namespace Critical.Trajectory.FirstContact.Outer
open PAM4D FixedMass MeasureTheory Modes Stay Filter Topology
open scoped FixedMass InnerProductSpace ComplexConjugate
local instance bornDefectFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 230000
variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  (φ : UnitTorusMollifier)
  (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
  (i : Cutoff) (k : Grid 4)
local notation "μ" => (P : Measure Ω)
open TwoLoop.Return

local notation "I" => Grid 4
variable {Q : KineticMatrix} {τ N K a c : ℝ} {p : TwoLoop.Endpoint}
open Shield.Alarm ProbabilityTheory Born
variable {δ C : ℝ} (y : Contact Ω δ)
attribute [local instance] Critical.fourier_separable
open Readout

theorem frozen_steps (z : Ω) :
    (1-y.a.shortGreen y.s*y.bare z)*y.G z = y.a.shortGreen y.s ∧
    y.G z*(1-y.bare z*y.a.shortGreen y.s) = y.a.shortGreen y.s := by
  have h₁ := inverse_step (H := y.b.V z) y.frozen_free (y.inverse z) (y.screened_add z)
  have h₂ := inverse_step (H := -(y.b.V z)) (y.inverse z) y.frozen_free (fun u => by
    rw [y.screened_add,ContinuousLinearMap.neg_apply,add_neg_cancel_right])
  constructor
  · rw [sub_mul,one_mul,Contact.bare,mul_neg,neg_mul,sub_neg_eq_add,← h₁,add_sub_cancel]
  rw [mul_sub,mul_one,← mul_assoc,Contact.bare,← h₂,sub_sub_cancel]

theorem trial_error (g c : ℝ) (z : Ω) (f : UnitTorusL2) :
    let K := y.a.shortGreen y.s
    let Y := freeNoise φ W i g z
    let H := y.bare z - Y + massDrift c
    let u := trial K Y f
    let d := defect K (y.bare z) Y f
    ⟪f,remainder φ W i y g c z f⟫_ℂ =
      ⟪u,H u⟫_ℂ - ⟪K (Y f),massDrift c (K (Y f))⟫_ℂ + ⟪d,y.G z d⟫_ℂ := by
  intro K Y H u d
  have hY (a b : UnitTorusL2) : ⟪a,Y b⟫_ℂ = ⟪Y a,b⟫_ℂ := by
    unfold Y freeNoise
    rw [ContinuousLinearMap.smul_apply,ContinuousLinearMap.smul_apply,
      inner_smul_left,inner_smul_right,Complex.conj_ofReal,torusMultiplication_symmetric _
        (fun x => Complex.conj_eq_iff_im.mpr (φ.sample_real W i.ε z x))]
  have hU (a b : UnitTorusL2) : ⟪a,y.bare z b⟫_ℂ = ⟪y.bare z a,b⟫_ℂ := by
    rw [Contact.bare,ContinuousLinearMap.neg_apply,ContinuousLinearMap.neg_apply,
      inner_neg_right,inner_neg_left,y.b.symm]
  obtain ⟨hl,hr⟩ := frozen_steps y z
  have he : y.bare z+y.bare z*y.G z*y.bare z = y.field z := by
    rw [Contact.bare,neg_mul,neg_mul,mul_neg,neg_neg,Contact.field]
  have hh := trial_pair hl hr (fun a b => (y.a.sym_short _ _ _).symm) hY hU (massDrift c) f f
  rw [he,y.return_error] at hh
  exact hh

end Critical.Trajectory.FirstContact.Outer
