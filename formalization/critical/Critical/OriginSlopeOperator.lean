import Critical.ContactEighthState
import Critical.OriginSlopeGreen

noncomputable section
namespace Critical.Trajectory.FirstContact.Outer
open PAM4D FixedMass MeasureTheory Modes Stay Filter Topology
open scoped FixedMass InnerProductSpace ComplexConjugate
local instance ovBeamSlopeOperatorFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
local instance ovBeamSlopeOperatorTop : TopologicalSpace.SeparableSpace UnitTorusL2 := separableSpace_unitTorusL2
set_option maxHeartbeats 320000
variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
local notation "μ" => (P : Measure Ω)
local notation "Op" => UnitTorusOperator
local notation "H" => UnitTorusL2
variable {M N : Op} {f g : H} {A B C D r : ℝ} {X Y : Ω → ℂ}

open TwoLoop.Return
local notation "I" => PAM4D.Grid 4


variable (φ : UnitTorusMollifier)
  (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
  (i : Cutoff) {δ : ℝ} (y : Contact Ω δ)
  {v a b d t p c γ : ℝ}

open Ward Modulation
local notation "ν" => (volume : Measure UnitTorus)
variable {U : Ω → H} {T : Ω → Op}

namespace Residual
open Born Shield.Alarm ProbabilityTheory

open Trajectory (centeredRead)
variable {F G Z : Ω → ℂ}

open Mass
variable {w M₀ E κ L : ℝ} {p₀ : Seed.Cover w}

open Shield.Method
variable {j : ℕ} {R V J : ℝ} {x x' : UnitTorus} {T₀ : Ω → Tape j}



variable {S₁ S₂ : Tape j → Op}


open Shield.Method.Vary.Gauge.Shot

namespace Slope
open TwoLoop.Return.Difference
variable {Q : KineticMatrix} {h : ℝ} (l : Fin 4)

def vector (Q : KineticMatrix) (hq : matrixCube Q (1/8)) (z : Ω) : Op :=
  (Real.sqrt y.S:ℂ) • (kernel l Q hq y.S y.positive * y.field z)

theorem measured (hq : matrixCube Q (1/8)) (f : H) :
    Measurable (fun z => vector y l Q hq z f) := by
  simp only [vector,ContinuousLinearMap.smul_apply,ContinuousLinearMap.mul_apply]
  exact ((kernel l Q hq y.S y.positive).continuous.measurable.comp
    (y.field_meas f)).const_smul (Real.sqrt y.S:ℂ)

theorem vector_bound (hq : matrixCube Q (1/8)) (z : Ω) (f : H) :
    ‖vector y l Q hq z f‖ ≤ 2*(y.S*‖y.field z f‖) := by
  have hp := y.positive
  rw [vector,ContinuousLinearMap.smul_apply,ContinuousLinearMap.mul_apply,norm_smul,
    Complex.norm_real,Real.norm_of_nonneg (Real.sqrt_nonneg _)]
  refine (mul_le_mul_of_nonneg_left ((kernel l Q hq y.S hp).le_of_opNorm_le
    (kernel_bound l hq hp) _) (Real.sqrt_nonneg _)).trans_eq ?_
  rw [← mul_assoc,← mul_assoc,mul_comm (Real.sqrt y.S) 2,mul_assoc 2,← sq,Real.sq_sqrt hp.le,mul_assoc]

theorem field_action (z : Ω) :
    y.field z = y.bare z + y.bare z * liftOp y z := by
  rw [Contact.field,liftOp,Contact.bare,← mul_assoc,neg_mul,mul_neg,neg_mul,neg_neg]

theorem lift_action (z : Ω) (f : H) :
    liftOp y z f = y.a.shortGreen y.s (y.field z f) := by
  have hh := (frozen_steps y z).1
  rw [sub_mul,one_mul] at hh
  have he : liftOp y z = y.a.shortGreen y.s * y.field z := by
    rw [field_action,liftOp,mul_add,← mul_assoc,← mul_assoc]
    have hg := congrArg (fun T : Op => T * y.bare z) hh
    dsimp at hg
    rw [sub_mul] at hg
    exact (eq_add_of_sub_eq hg)
  rw [he,ContinuousLinearMap.mul_apply]

def price (B δ : ℝ) := B+B^2/δ

variable {y}

theorem field_size (h : Frame y w B C κ) (z : Ω) (f : H) :
    y.S*‖y.field z f‖ ≤ price B δ*‖f‖ := by
  have hp := y.positive
  have hb := h.cost
  have hd := y.pos
  have hc : ∀ z, ‖y.b.V z‖ ≤ B/y.S := fun z => (le_div_iff₀' hp).mpr (h.bound z)
  refine (mul_le_mul_of_nonneg_left (y.field_bound (by positivity) hc f z) hp.le).trans_eq ?_
  unfold price
  field_simp
  ring

theorem vector_size (hq : matrixCube Q (1/8)) (h : Frame y w B C κ) (z : Ω) (f : H) :
    ‖vector y l Q hq z f‖ ≤ 2*price B δ*‖f‖ :=
  (vector_bound y l hq z f).trans (by
    rw [mul_assoc]; exact mul_le_mul_of_nonneg_left (field_size h z f) (by norm_num))

theorem approx (hq : matrixCube Q (1/8)) (hy : y.a = matrixHeat Q hq)
    (hf : Frame y w B C κ) (hh : 0 < h) (z : Ω) (f : H) :
    ‖vector y l Q hq z f - (w:ℂ) • change l h (liftOp y z f)‖ ≤
      6*(h/w)*price B δ*‖f‖ := by
  have hw := hf.lower
  have hr : Real.sqrt y.S=w := by rw [hf.time,Real.sqrt_sq hw.le]
  rw [vector,ContinuousLinearMap.smul_apply,ContinuousLinearMap.mul_apply,hr,← smul_sub,
    lift_action,norm_smul,Complex.norm_real,Real.norm_of_nonneg hw.le]
  refine (mul_le_mul_of_nonneg_left (kernel_error y l hq hy hh _) hw.le).trans ?_
  have hd := field_size hf z f
  rw [hf.time] at hd
  refine le_trans (b := 6*(h/w)*(w^2*‖y.field z f‖)) ?_ ?_
  · exact le_of_eq (by field_simp;ring)
  · rw [mul_assoc (6*(h/w))]
    exact mul_le_mul_of_nonneg_left hd (by positivity)

end Slope

end Residual
end Critical.Trajectory.FirstContact.Outer

