import Critical.TransitArcShellSum

noncomputable section
namespace Critical.Trajectory.FirstContact.Outer.Modulation
open PAM4D FixedMass MeasureTheory Modes Stay Filter Topology
open scoped FixedMass InnerProductSpace ComplexConjugate
local instance arcShellRapidFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
local instance arcShellRapidTop : TopologicalSpace.SeparableSpace UnitTorusL2 := separableSpace_unitTorusL2
set_option maxHeartbeats 240000
local notation "Op" => UnitTorusOperator
local notation "H" => UnitTorusL2
variable {M N : Op} {f g : H} {A B C D r : ℝ}

open TwoLoop.Return
local notation "I" => Grid 4
variable (k : I)

open Shield.Alarm Shield.Alarm.Mass Seed Set
variable {w κ : ℝ} {x y : UnitTorus} {b : Seed.Cover w}

open Residual
theorem shell_rapid (h : Rapid M w C κ) (hw : 0 < w) :
    SpatialPair M w κ (w^2*C*Real.exp (8*κ)) := by
  intro x y u v hu hv
  let R := dist x y-8*w
  have he : ⟪cut x R (M u),v⟫_ℂ = 0 := by
    rw [MeasureTheory.L2.inner_def]
    refine integral_eq_zero_of_ae ?_
    filter_upwards [cut_inside x R (M u),hv] with z hz hz'
    by_cases h₁ : dist z y ≤ w
    · have h₂ : ¬ dist z x ≤ R/4 := by
        unfold R
        linarith only [h₁,hw,dist_triangle x z y,dist_comm x z,dist_nonneg (x:=x) (y:=y)]
      rw [hz h₂,inner_zero_left]
      rfl
    rw [hz' h₁,inner_zero_right]
    rfl
  have hx : Inside u x (2*w) := by
    filter_upwards [hu] with z hz
    exact fun h => hz (fun h' => h (show dist z x ≤ 2*w from
      (show dist z x ≤ w from h').trans (by linarith only [hw])))
  rw [← sub_zero ⟪M u,v⟫_ℂ,← he,← inner_sub_left]
  refine (norm_inner_le_norm _ _).trans ((mul_le_mul_of_nonneg_right (h hx R)
    (norm_nonneg _)).trans_eq ?_)
  rw [mul_assoc (w^2*C) (Real.exp (8*κ)),← Real.exp_add]
  have eq : -(κ*(R/w)) = 8*κ + -κ*(dist x y/w) := by
    unfold R
    field_simp
    ring
  rw [eq]

end Critical.Trajectory.FirstContact.Outer.Modulation
