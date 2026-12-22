import Critical.TangentFourthPair
import Critical.AlarmMassSchur
import Critical.ModulationLocal

noncomputable section
namespace Critical.Trajectory.FirstContact.Outer.Block
open PAM4D FixedMass MeasureTheory Modes Filter Topology Modulation
open scoped FixedMass InnerProductSpace ComplexConjugate
local instance ovBlockTailFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 320000
local notation "I" => PAM4D.Grid 4
local notation "ν" => (volume : Measure UnitTorus)
local notation "Op" => UnitTorusOperator
local notation "H" => UnitTorusL2
open TwoLoop.Return.Difference.Fourth (cost cost_nonneg cost_neg tariff tariff_nonneg)
open Shield.Alarm Shield.Alarm.Mass
variable {w κ δ A B R C : ℝ} {M N : Op} {x y : UnitTorus} {u v : H}

structure Tail (w κ A : ℝ) (M : Op) : Prop where
  positive : 0 ≤ A
  bound : ∀ {x y : UnitTorus} {u v : H}, Inside u x w → Inside v y w →
    ‖⟪M u,v⟫_ℂ‖ ≤ A*Real.exp (-κ*(dist x y/w)) * ‖u‖ * ‖v‖

theorem variation (d : I) (x : UnitTorus) (h : Inside u y w) :
    ‖deviation d x u‖ ≤ cost d * (w+dist x y) * ‖u‖ := by
  apply Lp.norm_le_mul_norm_of_ae_le_mul
  filter_upwards [h,deviation_ae d x u] with z hz he
  rw [he,norm_mul]
  by_cases hu : z ∈ Shield.testing w y
  · have hh := (lipschitzWith_torusOperatorModeFn d).dist_le_mul z x
    rw [dist_eq_norm] at hh
    have hc : ‖Modulation.phase d z-Modulation.phase d x‖ ≤ cost d * dist z x := by
      simpa only [Modulation.phase,torusFourierMonomial,ContinuousMap.coe_mk,torusOperatorModeFn,
        inv_one,one_pow,Complex.ofReal_one,one_mul] using hh
    have he' : dist z x ≤ w+dist x y := by
      rw [dist_comm x y]
      exact (dist_triangle z y x).trans (add_le_add (show dist z y ≤ w from hu) le_rfl)
    exact mul_le_mul_of_nonneg_right (hc.trans (mul_le_mul_of_nonneg_left he' (cost_nonneg _)))
      (norm_nonneg _)
  rw [hz hu,norm_zero,mul_zero,mul_zero]

theorem test_bracket (d : I) (x : UnitTorus) (M : Op) (u v : H) :
    ⟪Modulation.bracket (shift d) M u,v⟫_ℂ =
      ⟪M (deviation d x u),v⟫_ℂ - ⟪M u,deviation (-d) x v⟫_ℂ := by
  have he : Modulation.phase (-d) x = conj (Modulation.phase d x) :=
    congrArg (fun f : FieldSample => f x) (torusFourierMonomial_neg d)
  have hc : ⟪shift d (M u),v⟫_ℂ = ⟪M u,shift (-d) v⟫_ℂ := by
    simpa only [neg_neg] using shift_dual (-d) (M u) v
  simp only [Modulation.bracket,ContinuousLinearMap.sub_apply,ContinuousLinearMap.mul_apply,
    Modulation.deviation,ContinuousLinearMap.smul_apply,ContinuousLinearMap.one_apply,map_sub,map_smul,
    inner_sub_left,inner_sub_right,inner_smul_left,inner_smul_right,he,hc]
  ring

theorem lower_rate (hk : 0 < κ) (R : ℝ) (hr : 0 ≤ R) :
    Real.exp (-κ*R)*(2+R) ≤ (2+2/κ)*Real.exp (-(κ/2)*R) := by
  rw [show -(κ/2)*R = -κ*R+κ/2*R by ring,Real.exp_add,mul_left_comm]
  apply mul_le_mul_of_nonneg_left _ (Real.exp_pos _).le
  have he := Real.add_one_le_exp (κ/2*R)
  have hh : R ≤ (2/κ)*Real.exp (κ/2*R) :=
    (show R = (2/κ)*(κ/2*R) by field_simp;ring).trans_le
      (mul_le_mul_of_nonneg_left (by linarith only [he]) (by positivity))
  linarith only [hh,Real.one_le_exp_iff.mpr (show 0 ≤ κ/2*R by positivity)]

private theorem combine (hw : 0 < w) (hk : 0 < κ) (a b c d t : ℝ)
    (ha : 0 ≤ a) (hc : 0 ≤ c) (hb : 0 ≤ b) (hd : 0 ≤ d) (ht : 0 ≤ t) :
    a * Real.exp (-κ*(t/w)) * (d*w*b) * c +
    a * Real.exp (-κ*(t/w)) * b * (d*(w+t)*c) ≤
    a * ((2+2/κ)*w*d) * Real.exp (-(κ/2)*(t/w)) * b * c := by
  convert mul_le_mul_of_nonneg_left (lower_rate hk (t/w) (by positivity))
    (show 0 ≤ a*w*d*b*c by positivity) using 1
  · field_simp
    ring
  · ring

theorem centered_inside (d : I) (x : UnitTorus) (h : Inside u y w) :
    Inside (Modulation.deviation d x u) y w := by
  filter_upwards [h,deviation_ae d x u] with z hz he hh
  rw [he,hz hh,mul_zero]

theorem Tail.next (h : Tail w κ A M) (hw : 0 < w) (hk : 0 < κ) (d : I) :
    Tail w (κ/2) (A * ((2+2/κ)*w*cost d)) (Modulation.bracket (shift d) M) := by
  have ha := h.positive
  have hd := cost_nonneg d
  refine ⟨by positivity,?_⟩
  intro x y u v hx hy
  rw [test_bracket d x]
  have hl := (h.bound (deviation_inside d hx) hy).trans
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (variation d x hx)
      (by positivity)) (norm_nonneg _))
  have hr := (h.bound hx (centered_inside (-d) x hy)).trans
    (mul_le_mul_of_nonneg_left (variation (-d) x hy) (by positivity))
  rw [cost_neg] at hr
  rw [dist_self,add_zero] at hl
  refine (norm_sub_le _ _).trans ((add_le_add hl hr).trans ?_)
  exact combine hw hk _ _ _ _ _ ha (norm_nonneg _) (norm_nonneg _) hd dist_nonneg

end Critical.Trajectory.FirstContact.Outer.Block

