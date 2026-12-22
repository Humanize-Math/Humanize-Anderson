import Critical.MaskMoments
import Critical.GapTruncation

/-! A pointwise comparison with doubled heat time controls the second
spatial moment uniformly, with no small-time restriction. -/
noncomputable section
namespace Critical.Shield
open FixedMass PAM4D MeasureTheory Screen.CutHeat
open scoped FixedMass
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 480000

theorem heat_point {σ : ℝ} (hσ : 0 < σ) (z : UnitTorus × UnitTorus) :
    H σ z * dist z.1 z.2 ^ 2 ≤ 32*σ * H (2*σ) z := by
  let d := dist z.1 z.2
  let b := d / (4*σ)
  let y := d^2 / (8*σ)
  have hw := compactUnitHeat_weight_le_doubled (β := b) hσ zero_lt_one (z.1-z.2)
  simp only [one_pow,mul_one,div_one] at hw
  have hd : dist (z.1-z.2) 0 = d := by
    unfold d
    rw [← dist_sub_right z.1 z.2 z.2,sub_self]
  rw [hd, show 2*σ*b^2 = y by unfold y b; field_simp; ring,
    show b*d = y+y by unfold y b; field_simp; ring,Real.exp_add] at hw
  have he : H σ z * Real.exp y ≤ 4 * H (2*σ) z := by
    apply le_of_mul_le_mul_right _ (Real.exp_pos y)
    rw [mul_assoc]
    exact hw.trans_eq (by unfold H; ring)
  have hy : y ≤ Real.exp y := by linarith only [Real.add_one_le_exp y]
  calc
    _ = H σ z * y * (8*σ) := by unfold y d; field_simp
    _ ≤ 4 * H (2*σ) z * (8*σ) := mul_le_mul_of_nonneg_right
      ((mul_le_mul_of_nonneg_left hy (heat_nonneg σ z)).trans he) (by positivity)
    _ = _ := by ring

theorem heat_moment {σ : ℝ} (hσ : 0 < σ) {K : UnitTorus × UnitTorus → ℂ}
    (hk : Measurable K) {B : ℝ} (hb : 0 ≤ B) (hK : ∀ z, ‖K z‖ ≤ B)
    (hu : ∀ z, ‖K z‖ ≤ H σ z) :
    HasMoment (boundedIntegralKernelOperator hk hb hK) (32*σ) := by
  have h (z : UnitTorus × UnitTorus) :
      ‖K z‖ * dist z.1 z.2 ^ 2 ≤ 32*σ * H (2*σ) z :=
    (mul_le_mul_of_nonneg_right (hu z) (sq_nonneg _)).trans (heat_point hσ z)
  have h₂ : 0 < 2*σ := by positivity
  have hc : Continuous (H (2*σ)) :=
    (uvCompactTorusHeat4_continuous h₂).comp (continuous_fst.sub continuous_snd)
  refine ⟨⟨K,B,hb,hk,hK,?_,?_⟩,rfl⟩
  · refine .of_forall fun x => ?_
    have he : Continuous (fun y : UnitTorus => 32*σ * H (2*σ) (x,y)) :=
      continuous_const.mul (hc.comp (continuous_const.prodMk continuous_id))
    have hi := he.integrable_of_hasCompactSupport (μ := (volume : Measure UnitTorus))
      (HasCompactSupport.of_compactSpace _)
    refine (integral_mono_of_nonneg (.of_forall fun _ => by positivity) hi
      (.of_forall fun y => h (x,y))).trans_eq ?_
    rw [integral_const_mul,row_mass h₂,mul_one]
  · refine .of_forall fun y => ?_
    have he : Continuous (fun x : UnitTorus => 32*σ * H (2*σ) (x,y)) :=
      continuous_const.mul (hc.comp (continuous_id.prodMk continuous_const))
    have hi := he.integrable_of_hasCompactSupport (μ := (volume : Measure UnitTorus))
      (HasCompactSupport.of_compactSpace _)
    refine (integral_mono_of_nonneg (.of_forall fun _ => by positivity) hi
      (.of_forall fun x => h (x,y))).trans_eq ?_
    rw [integral_const_mul,column_mass h₂,mul_one]

end Critical.Shield

