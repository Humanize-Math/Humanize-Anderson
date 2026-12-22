import Critical.TransitArcShellSum

noncomputable section
namespace Critical.Trajectory.FirstContact.Outer.Modulation
open PAM4D FixedMass MeasureTheory Modes Stay Filter Topology
open scoped FixedMass InnerProductSpace ComplexConjugate
local instance arcShellBracketFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
local instance arcShellBracketTop : TopologicalSpace.SeparableSpace UnitTorusL2 := separableSpace_unitTorusL2
set_option maxHeartbeats 240000
local notation "Op" => UnitTorusOperator
local notation "H" => UnitTorusL2
variable {M N : Op} {f g : H} {A B C D r : ℝ}

open TwoLoop.Return
local notation "I" => Grid 4
variable (k : I)

open Shield.Alarm Shield.Alarm.Mass Seed Set
variable {w κ : ℝ} {x y : UnitTorus} {b : Seed.Cover w}

theorem shifted_pair (x : UnitTorus) (M : Op) (f g : H) :
    ⟪bracket (shift k) M f,g⟫_ℂ =
      ⟪M (deviation k x f),g⟫_ℂ - ⟪M f,deviation (-k) x g⟫_ℂ := by
  have he : phase (-k) x = conj (phase k x) :=
    congrArg (fun f : FieldSample => f x) (torusFourierMonomial_neg k)
  have hh : ⟪shift k (M f),g⟫_ℂ = ⟪M f,shift (-k) g⟫_ℂ := by
    simpa only [neg_neg] using shift_dual (-k) (M f) g
  simp only [bracket,ContinuousLinearMap.sub_apply,ContinuousLinearMap.mul_apply,
    deviation,ContinuousLinearMap.smul_apply,ContinuousLinearMap.one_apply,map_sub,map_smul,
    inner_sub_left,inner_sub_right,inner_smul_left,inner_smul_right,hh,he,sub_sub_sub_cancel_right]

theorem shell_absorb (hr : 0 ≤ r) (hk : 0 < κ) :
    Real.exp (-κ*r)*(2+r) ≤ (2+2/κ)*Real.exp (-(κ/2)*r) := by
  have hh : (2+r) ≤ (2+2/κ)*Real.exp (κ/2*r) := by
    have hu := Real.add_one_le_exp (κ/2*r)
    have h₀ := mul_le_mul_of_nonneg_left hu (show 0 ≤ 2+2/κ by positivity)
    refine le_trans ?_ h₀
    field_simp
    rw [le_div_iff₀ (show 0 < κ*2 by positivity)]
    linarith only [hk, hr, mul_nonneg (sq_nonneg κ) hr]
  refine (mul_le_mul_of_nonneg_left hh (Real.exp_pos _).le).trans_eq ?_
  rw [mul_left_comm,← Real.exp_add,show -κ*r+κ/2*r = -(κ/2)*r by ring]

theorem SpatialPair.next (h : SpatialPair M w κ A) (ha : 0 ≤ A)
    (hw : 0 < w) (hc : 0 < κ) (hk : squareSum (periodicFrequency 1 k) ≤ 128) :
    SpatialPair (bracket (shift k) M) w (κ/2) (128*w*A*(2+2/κ)) := by
  intro x y f g hf hg
  have hk' : squareSum (periodicFrequency 1 (-k)) ≤ 128 := by
    simpa only [squareSum,periodicFrequency,gridPoint,Pi.neg_apply,Int.cast_neg,
      mul_neg,neg_sq] using hk
  have hy : Inside g x (w+dist x y) := by
    filter_upwards [hg] with z hz
    intro he
    exact hz (fun h => he (show dist z x ≤ w+dist x y from (dist_triangle z y x).trans
      (add_le_add h (dist_comm y x).le)))
  rw [shifted_pair k x]
  have hp := deviation_norm (-k) hk' (add_nonneg hw.le dist_nonneg) hy
  have h₁ := (h (deviation_inside k hf) hg).trans
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (deviation_norm k hk hw.le hf)
      (by positivity)) (norm_nonneg _))
  have h₂ : ‖⟪M f,deviation (-k) x g⟫_ℂ‖ ≤
      A*Real.exp (-κ*(dist x y/w))*‖f‖*(128*(w+dist x y)*‖g‖) := by
    have he : Inside (deviation (-k) x g) y w := by
      filter_upwards [hg,deviation_ae (-k) x g] with z hz he hh
      rw [he,hz hh,mul_zero]
    exact (h hf he).trans (mul_le_mul_of_nonneg_left hp (by positivity))
  refine (norm_sub_le _ _).trans ((add_le_add h₁ h₂).trans ?_)
  have hu := shell_absorb (div_nonneg (dist_nonneg (x:=x) (y:=y)) hw.le) hc
  refine le_trans ?_ ((mul_le_mul_of_nonneg_left hu
    (show 0 ≤ 128*w*A*‖f‖*‖g‖ by positivity)).trans_eq (by ring))
  apply le_of_eq
  field_simp
  ring

end Critical.Trajectory.FirstContact.Outer.Modulation
