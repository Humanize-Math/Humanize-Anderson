import Critical.AlarmMaskWeak
import Critical.AlarmMaskRadial
import Critical.AlarmMaskLens

/-! Outside a larger lens, testing against a compactly supported
rescaled vector gains the ratio of the two radii. -/
noncomputable section
namespace Critical.Shield.Alarm
open FixedMass PAM4D MeasureTheory Modes Seed Filter
open scoped ENNReal FixedMass InnerProductSpace Topology ComplexConjugate
local instance maskResponseFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 960000


namespace Mass
variable {D w r A γ M t C : ℝ} {z : UnitTorus}

theorem exterior_response (hw : 0 < w) (hg : 0 < γ) (hd : SpatialCost (γ/4) D)
    (ht : 0 < t) (hm : 0 ≤ M) (hc : 0 ≤ C) (hr : 0 < r)
    {s : ℝ} (hs : 0 < s) (V : UnitTorusOperator) (u : UnitTorusL2)
    (φ : C(UnitTorus,ℝ)) (hφ : ∀ x, φ x ∈ Set.Icc (0:ℝ) 1)
    (hK : ∀ x y, ‖physicalHeatSmoothedKernel hs V (x,y)‖ ≤ C/w^6 * Real.exp (-γ*(dist x y/w)))
    (hu : ∀ᵐ y ∂(volume : Measure UnitTorus), ‖u y‖ ≤ t⁻¹*M ∧ (A*r < dist y z → u y = 0) ∧
      (dist y z ≤ (2*A+1)*r → φ y = 1)) :
    let S : UnitTorusOperator := torusFourierHeat s hs.le
    let T := t • S (V (S u))
    ‖T-Screen.multiplication φ T‖ ≤ C*M*D*Real.sqrt D/(γ/4) * (w/r) := by
  intro S T
  have hh := hd.bound
  let E := C*M*D * Real.exp (-(γ/4)*(r/w))
  have he : 0 ≤ E := by unfold E; positivity
  refine (exterior_l2 (z := z) he hw hd _ ?_).trans ?_
  · filter_upwards [Lp.coeFn_sub T (Screen.multiplication φ T),HalfMask.point φ T,hu,
      Lp.coeFn_smul t (S (V (S u))),physicalHeatSmoothedKernel_is_integral_kernel hs V u]
      with x h₁ h₂ h₃ h₄ h₅
    rw [h₁,Pi.sub_apply,h₂,← one_sub_mul,norm_mul,← Complex.ofReal_one,← Complex.ofReal_sub,
      Complex.norm_real,Real.norm_of_nonneg (sub_nonneg.mpr (hφ x).2)]
    rcases le_or_gt (dist x z) ((2*A+1)*r) with hx|hx
    · rw [h₃.2.2 hx,sub_self,zero_mul]
      exact mul_nonneg (by positivity) (radial_pos _ _ _).le
    refine (mul_le_of_le_one_left (norm_nonneg _) (sub_le_self _ (hφ x).1)).trans ?_
    have h₆ : S (V (S u)) x = _ := h₅.symm
    rw [show T = t • S (V (S u)) from rfl,h₄,Pi.smul_apply,norm_smul,Real.norm_of_nonneg ht.le,h₆]
    refine (exterior_sample hw hg hd ht hm hc hx.le (fun y =>
      physicalHeatSmoothedKernel hs V (x,y)) u (hK x) (hu.mono fun _ hy => ⟨hy.1,hy.2.1⟩)).trans_eq ?_
    unfold E
    ring
  · have h₀ : Real.exp (-(γ/4)*(r/w)) ≤ 1/(γ/4*(r/w)) := by
      rw [neg_mul,Real.exp_neg,one_div]
      exact inv_anti₀ (by positivity) (by linarith only [Real.add_one_le_exp (γ/4*(r/w))])
    unfold E
    refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h₀
      (by positivity : 0 ≤ C*M*D)) (Real.sqrt_nonneg _)).trans_eq ?_
    field_simp
    ring

end Mass
end Critical.Shield.Alarm
