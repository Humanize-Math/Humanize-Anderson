import PaperAlignment.CollarGeneral

noncomputable section
namespace Critical.Collar.General
open PAM4D FixedMass MeasureTheory Modes Readout Filter Topology LocalAverage
open scoped FixedMass InnerProductSpace ComplexConjugate
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 1300000

def scalar (σ : ℝ) : UnitTorusOperator :=
  -(Complex.I * (σ : ℂ)) • (1 : UnitTorusOperator)

def reduced (E : UnitTorusOperator) (t : ℝ) (u f : UnitTorusL2) :=
  Real.sqrt (‖E u‖^2 + t^2*‖E f‖^2)

theorem scalar_facts {σ : ℝ} (hs : 0 < σ) :
    Dissipative (scalar σ) σ ∧ RealShift (scalar σ) ∧ ‖scalar σ‖ = σ ∧ loss (scalar σ) σ = 2 := by
  have he : ‖scalar σ‖ = σ := by
    have hi : ‖(1 : UnitTorusOperator)‖ = 1 := by
      refine le_antisymm ContinuousLinearMap.norm_id_le ?_
      have h := (1 : UnitTorusOperator).le_opNorm (torusOperatorMode 1 (0 : Grid 4))
      rwa [ContinuousLinearMap.one_apply, (torusOperatorMode_orthonormal 1).norm_eq_one,mul_one] at h
    unfold scalar
    rw [norm_smul (-(Complex.I * (σ : ℂ))) (1 : UnitTorusOperator),norm_neg,norm_mul,Complex.norm_I,one_mul,Complex.norm_real,
        Real.norm_of_nonneg hs.le,hi,mul_one]
  refine ⟨?_,?_,he,by rw [loss,he,div_self hs.ne']; norm_num⟩
  · intro u
    rw [scalar,ContinuousLinearMap.smul_apply,ContinuousLinearMap.one_apply,
        inner_smul_left,inner_self_eq_norm_sq_to_K]
    simp [Complex.mul_im,Complex.mul_re,← Complex.ofReal_pow]
  · intro u
    rw [scalar,map_smulₛₗ,ContinuousLinearMap.smul_apply,
      ContinuousLinearMap.smul_apply,unitTorusL2Conjugation_smul]
    have hi : ContinuousLinearMap.adjoint (1 : UnitTorusOperator) = 1 := by
      apply ContinuousLinearMap.ext
      intro z
      apply ext_inner_right ℂ
      intro y
      rw [ContinuousLinearMap.adjoint_inner_left]; rfl
    simp [hi]

theorem scalar_amplitude {t σ : ℝ} (ht : 0 < t) (hs : 0 < σ) (hm : t*σ ≤ 3)
    (E : UnitTorusOperator) (u f : UnitTorusL2) :
    amplitude E (scalar σ) t u f ≤ 4 * reduced E t u f := by
  have h : (t*σ)^2 * ‖E u‖^2 ≤ 9 * ‖E u‖^2 :=
    mul_le_mul_of_nonneg_right (by nlinarith [mul_pos ht hs]) (sq_nonneg _)
  unfold amplitude reduced
  rw [scalar,ContinuousLinearMap.smul_apply,ContinuousLinearMap.one_apply,map_smul,
    norm_smul (-(Complex.I * (σ : ℂ))) (E u),norm_neg,norm_mul,Complex.norm_I,one_mul,
    Complex.norm_real,Real.norm_of_nonneg hs.le]
  apply Real.sqrt_le_iff.mpr
  refine ⟨by positivity,?_⟩
  rw [mul_pow (4:ℝ),Real.sq_sqrt (by positivity)]
  nlinarith only [h, sq_nonneg ‖E u‖, sq_nonneg (t*‖E f‖)]

end Critical.Collar.General
