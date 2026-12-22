import Critical.AnnulusFreeGradientChange
import Critical.SpatialFourthMultiplier

noncomputable section
namespace Critical.Shield.Spatial.Gate
open PAM4D FixedMass MeasureTheory Metric Fourth Tangent.FreeSum
open scoped FixedMass InnerProductSpace ContinuousMap
local instance gradCutTiltFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
local notation "ν" => (volume : Measure UnitTorus)
variable {κ r R : ℝ}



variable {a s D : ℝ} {x y c : UnitTorus}

theorem tilt_cut_bound (hs : 0 < s) (hr : 0 < r)
    (ha : |a| * s ≤ κ*r) (hk : 0 ≤ κ) (hD : R+2*s+s ≤ D*s)
    (hd : dist y x ≤ s) (Q : C(UnitTorus,ℝ)) :
    Real.exp (-a*(dist x c/r))*‖cut y R s Q‖ ≤
      Real.exp (κ*D)*‖tilt a r c Q‖ := by
  rw [← le_div_iff₀' (Real.exp_pos _)]
  refine (ContinuousMap.norm_le _ (by positivity)).mpr fun z => ?_
  rw [le_div_iff₀' (Real.exp_pos _),Real.norm_eq_abs]
  by_cases hz : z ∈ region y R s
  · have hb : dist z x/s ≤ D := by
      exact (div_le_iff₀ hs).mpr ((dist_triangle z y x).trans ((add_le_add
        (show dist z y ≤ R+2*s from hz) hd).trans hD))
    have he := tilt_pointwise hs hr ha c x z
    rw [←Real.exp_add,←Real.exp_add,Real.exp_le_exp] at he
    have hu : Real.exp (-a*(dist x c/r)) ≤
        Real.exp (κ*D)*Real.exp (-a*(dist z c/r)) := by
      rw [←Real.exp_add,Real.exp_le_exp]
      linarith only [he,mul_le_mul_of_nonneg_left hb hk]
    refine (mul_le_mul hu (cut_size y R s Q z) (abs_nonneg _) (by positivity)).trans ?_
    rw [mul_assoc]
    apply mul_le_mul_of_nonneg_left _ (Real.exp_pos _).le
    have h := (tilt a r c Q).norm_coe_le_norm z
    change ‖Real.exp (-a*(dist z c/r))*Q z‖ ≤ _ at h
    simpa only [norm_mul,Real.norm_of_nonneg (Real.exp_pos _).le,Real.norm_eq_abs,
      abs_of_pos (Real.exp_pos _)] using h
  rw [cut_far Q hs hz,abs_zero,mul_zero]
  positivity

end Critical.Shield.Spatial.Gate
