import PaperAlignment.CommonAnchorEnvelope

/-! Resolvent comparison at an arbitrary common measurement matrix. -/
noncomputable section
namespace Critical.Shield.Reset
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter Set
open Alarm Alarm.Mass Method Method.MeanPath Method.Vary Trajectory.Body
open scoped FixedMass InnerProductSpace ComplexConjugate NNReal ENNReal
local instance commonAnchorLegUnit : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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



open MatrixSmoothing
variable {σ A : ℝ} {hσ : 0 < σ} {hu : σ ≤ 1}

variable {f : UnitTorus → UnitTorusL2} {U : Reference y} {V : Reference z} {γ : ℝ}


def anchorCost {y z : Contact (Space Ω) β} (U : Reference y) (V : Reference z)
    (f : UnitTorus → UnitTorusL2) (w : Space Ω) (p : UnitTorus × UnitTorus) (T : UnitTorusOperator) :=
  ((y.S^3:ℝ):ℂ)*⟪U.R w (f p.1),T (V.R w (f p.2))⟫_ℂ

def anchorForm {y : Contact (Space Ω) β} (U : Reference y)
    (f : UnitTorus → UnitTorusL2) (w : Space Ω) (p : UnitTorus × UnitTorus) :=
  ((y.S^3:ℝ):ℂ)*⟪f p.1,(U.R w - U.heat.shortGreen y.s) (f p.2)⟫_ℂ

theorem anchorForm_diff (hH : U.heat = V.heat) (ha : y.a = z.a) (ht : y.s = z.s) (w : Space Ω)
    (p : UnitTorus × UnitTorus) :
    anchorForm U f w p - anchorForm V f w p = anchorCost U V f w p (z.b.V w - y.b.V w) := by
  have hs : y.S = z.S := by rw [Contact.S,Contact.S,ht]
  rw [anchorForm,anchorForm,←hs,←hH,←ht,←mul_sub,←inner_sub_right,
    ←ContinuousLinearMap.sub_apply,sub_sub_sub_cancel_right,
    U.resolvent V hH ha ht,ContinuousLinearMap.mul_apply,ContinuousLinearMap.mul_apply,
    ←U.heat.sym_screen y.s y.b U.R U.inverse]
  rfl

theorem anchorLegBound (U : Reference y) (hσ : 0 < σ) (hu : σ ≤ 1) (hs : y.S ≤ 1)
    (x : UnitTorus) :
    ‖leg U.heat hσ hu y.positive x‖ ≤ heatConstant (σ/2)/(2*y.S^2) := by
  have hh := leg_bound U.heat hσ hu y.positive hs x
  have hc : heatConstant (σ/2)/(2*y.S^2) = 2*(heatConstant σ/y.S^2) := by
    have hy := y.positive
    unfold heatConstant
    field_simp
    ring
  rw [hc]
  exact hh.trans (le_mul_of_one_le_left ((norm_nonneg _).trans hh) (by norm_num : (1:ℝ) ≤ 2))

theorem anchorCost_initial (U : Reference y) (V : Reference z) (ht : y.s = z.s) (w : Space Ω) (p : UnitTorus × UnitTorus)
    (hf : ∀ x, ‖f x‖ ≤ C/(2*y.S^2)) {T : UnitTorusOperator} (hd : ‖T‖ ≤ D) :
    ‖anchorCost U V f w p T‖ ≤ y.S*D*(C/β)^2 := by
  have hs : y.S = z.S := by rw [Contact.S,Contact.S,ht]
  have hp := y.positive
  have hb := y.pos
  have hD := (norm_nonneg _).trans hd
  have hL : 0 ≤ C/(2*y.S^2) := (norm_nonneg _).trans (hf 0)
  have hl := ((U.R w).le_opNorm _).trans
    (mul_le_mul (U.bound w) (hf p.1) (norm_nonneg _) (by positivity))
  have hr := ((V.R w).le_opNorm _).trans
    (mul_le_mul (V.bound w) (hf p.2) (norm_nonneg _)
      (div_nonneg z.positive.le (half_pos hb).le))
  rw [←hs] at hr
  rw [anchorCost,norm_mul,Complex.norm_real,Real.norm_of_nonneg (by positivity : 0 ≤ y.S^3)]
  refine (mul_le_mul_of_nonneg_left ((norm_inner_le_norm _ _).trans (mul_le_mul hl
    ((T.le_opNorm _).trans (mul_le_mul hd hr (norm_nonneg _) hD)) (norm_nonneg _)
    ((norm_nonneg _).trans hl))) (by positivity : 0 ≤ y.S^3)).trans_eq ?_
  field_simp
  ring

end Critical.Shield.Reset
