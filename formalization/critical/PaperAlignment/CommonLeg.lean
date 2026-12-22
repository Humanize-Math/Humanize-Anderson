import PaperAlignment.CommonKernel

/-! Resolvent form of the rescaled kernel difference. The two insertion
histories enter linearly, with opposite signs. -/
noncomputable section
namespace Critical.Shield.Reset
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter Set
open Alarm Alarm.Mass Method Method.MeanPath Method.Vary Trajectory.Body
open scoped FixedMass InnerProductSpace ComplexConjugate NNReal ENNReal
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 420000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {β N M K B J C n : ℝ} {q : Plan β} {m : Method q.setup}
  {a : Course (Space Ω) m} {i j : ℕ} {x : Trajectory.Body}

open Trajectory.FirstContact
variable {b : Course (Space Ω) m} {n' t D η : ℝ} {y z : Contact (Space Ω) β}
  {u v : Space Ω → UnitTorusL2}


variable {f : UnitTorus → UnitTorusL2}

def legEntry (y : Contact (Space Ω) β) (f : UnitTorus → UnitTorusL2)
    (w : Space Ω) (p : UnitTorus × UnitTorus) :=
  smoothEntry y (fun x => y.a.shortGreen y.s (f x)) w p

theorem legEntry_eq (y : Contact (Space Ω) β) (f : UnitTorus → UnitTorusL2)
    (w : Space Ω) (p : UnitTorus × UnitTorus) :
    legEntry y f w p = ((y.S^3:ℝ):ℂ)*
      ⟪f p.1,(y.G w - y.a.shortGreen y.s) (f p.2)⟫_ℂ := by
  have he : y.G w - y.a.shortGreen y.s =
      y.a.shortGreen y.s * y.field w * y.a.shortGreen y.s :=
    Contact.screened_expansion y.frozen_free (y.inverse w) (y.screened_add w)
  rw [legEntry,smoothEntry,he,ContinuousLinearMap.mul_apply,ContinuousLinearMap.mul_apply,
    ←y.a.sym_short]

theorem common_resolvent (ha : y.a = z.a) (ht : y.s = z.s) (w : Space Ω) :
    y.G w - z.G w = y.G w * (z.b.V w - y.b.V w) * z.G w := by
  ext g : 1
  let u : UnitTorusDomain := ⟨z.G w g,(z.inverse w).inDomain g⟩
  have hu : z.T w u = g := (z.inverse w).apply_inverse g
  have hh : z.T w u - y.T w u = (z.b.V w - y.b.V w) (z.G w g) := by
    rw [z.screened_add,y.screened_add,ha,ht,add_sub_add_left_eq_sub]
    rfl
  rw [ContinuousLinearMap.sub_apply,ContinuousLinearMap.mul_apply,
    ContinuousLinearMap.mul_apply,←hh,map_sub,(y.inverse w).inverse_apply u,hu]

def legCost (y z : Contact (Space Ω) β) (f : UnitTorus → UnitTorusL2)
    (w : Space Ω) (p : UnitTorus × UnitTorus) (T : UnitTorusOperator) :=
  ((y.S^3:ℝ):ℂ)*⟪y.G w (f p.1),T (z.G w (f p.2))⟫_ℂ

theorem legEntry_diff (ha : y.a = z.a) (ht : y.s = z.s) (w : Space Ω)
    (p : UnitTorus × UnitTorus) :
    legEntry y f w p - legEntry z f w p = legCost y z f w p (z.b.V w - y.b.V w) := by
  have hs : y.S = z.S := by rw [Contact.S,Contact.S,ht]
  rw [legEntry_eq,legEntry_eq,←hs,ha,ht,←mul_sub,←inner_sub_right,
    ←ContinuousLinearMap.sub_apply,sub_sub_sub_cancel_right,
    common_resolvent ha ht,ContinuousLinearMap.mul_apply,ContinuousLinearMap.mul_apply,
    ←y.a.sym_screen y.s y.b y.G y.inverse]
  rfl

theorem legCost_initial (ht : y.s = z.s) (w : Space Ω) (p : UnitTorus × UnitTorus)
    (hf : ∀ x, ‖f x‖ ≤ C/y.S^2) {T : UnitTorusOperator} (hd : ‖T‖ ≤ D) :
    ‖legCost y z f w p T‖ ≤ y.S*D*(C/β)^2 := by
  have hs : y.S = z.S := by rw [Contact.S,Contact.S,ht]
  have hp := y.positive
  have hb := y.pos
  have hD := (norm_nonneg _).trans hd
  have hL : 0 ≤ C/y.S^2 := (norm_nonneg _).trans (hf 0)
  have hl := ((y.G w).le_opNorm _).trans
    (mul_le_mul (y.solve w).choose_spec.2 (hf p.1) (norm_nonneg _) (by positivity))
  have hr := ((z.G w).le_opNorm _).trans
    (mul_le_mul (z.solve w).choose_spec.2 (hf p.2) (norm_nonneg _)
      (div_nonneg z.positive.le hb.le))
  rw [←hs] at hr
  rw [legCost,norm_mul,Complex.norm_real,Real.norm_of_nonneg (by positivity : 0 ≤ y.S^3)]
  refine (mul_le_mul_of_nonneg_left ((norm_inner_le_norm _ _).trans (mul_le_mul hl
    ((T.le_opNorm _).trans (mul_le_mul hd hr (norm_nonneg _) hD)) (norm_nonneg _)
    ((norm_nonneg _).trans hl))) (by positivity : 0 ≤ y.S^3)).trans_eq ?_
  field_simp
  ring

end Critical.Shield.Reset
