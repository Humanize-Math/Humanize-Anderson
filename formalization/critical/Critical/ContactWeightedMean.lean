import Critical.ContactLift
import FixedMass.RareHeatTail

/-! Control of both cell integrals by a single weighted integral of the
actual kernel on the product torus. This also applies without translation
invariance. -/
noncomputable section
namespace Critical.Stay.Source
open PAM4D FixedMass MeasureTheory Filter
open scoped FixedMass
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 370000
local notation "ν" => (volume : Measure UnitTorus)

def meanWeight (S : ℝ) (z : UnitTorus) := 1 + dist z 0 ^ 2 / S

def meanPrice (V : UnitTorus × UnitTorus → ℂ) (S : ℝ) :=
  ∫ p, meanWeight S (p.2-p.1) * ‖V p‖ ∂(ν).prod ν

variable {V : UnitTorus × UnitTorus → ℂ} {S : ℝ}

theorem continuous_meanWeight (S : ℝ) : Continuous (meanWeight S) := by
  unfold meanWeight
  fun_prop

theorem one_le_meanWeight (hs : 0 < S) (z) : 1 ≤ meanWeight S z :=
  le_add_of_nonneg_right (div_nonneg (sq_nonneg _) hs.le)

theorem weighted_integrable (hv : Continuous V) (S : ℝ) :
    Integrable (fun z => meanWeight S z * |relative V z|) := by
  obtain ⟨C,h⟩ := (isCompact_range (continuous_meanWeight S)).isBounded.exists_norm_le
  have hi := (relative_integrable hv).abs
  exact (hi.const_mul C).mono' ((continuous_meanWeight _).aestronglyMeasurable.mul hi.1)
    (.of_forall fun z => by
      rw [norm_mul, Real.norm_of_nonneg (abs_nonneg _)]
      exact mul_le_mul_of_nonneg_right (h _ (Set.mem_range_self _)) (abs_nonneg _))

theorem relative_price (hv : Continuous V) (hs : 0 < S) :
    (∫ z, meanWeight S z * |relative V z|) ≤ meanPrice V S := by
  let G (p : UnitTorus × UnitTorus) := meanWeight S (p.2-p.1) * ‖V p‖
  let F (p : UnitTorus × UnitTorus) := meanWeight S p.2 * ‖V (p.1,p.1+p.2)‖
  have hG : Continuous G :=
    ((continuous_meanWeight S).comp (continuous_snd.sub continuous_fst)).mul hv.norm
  have hF : Continuous F :=
    ((continuous_meanWeight S).comp continuous_snd).mul
      (hv.comp (continuous_fst.prodMk (continuous_fst.add continuous_snd))).norm
  have hi : Integrable G ((ν).prod ν) :=
    hG.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hj : Integrable F ((ν).prod ν) :=
    hF.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have he (x : UnitTorus) : (∫ y, G (x,y)) = ∫ z, F (x,z) := by
    rw [← integral_add_left_eq_self (μ := ν) (fun y => G (x,y)) x]
    simp only [G,F,add_sub_cancel_left]
  change _ ≤ ∫ p, G p ∂(ν).prod ν
  rw [integral_prod _ hi]
  simp_rw [he]
  have hh : Integrable (Function.uncurry (fun x z => F (x,z))) ((ν).prod ν) := hj
  rw [integral_integral_swap hh]
  apply integral_mono (weighted_integrable hv S) hj.integral_prod_right
  intro z
  change meanWeight S z * |relative V z| ≤ ∫ x, meanWeight S z * ‖V (x,x+z)‖
  rw [integral_const_mul]
  apply mul_le_mul_of_nonneg_left _ (zero_le_one.trans (one_le_meanWeight hs _))
  have hk : Continuous (fun x => V (x,x+z)) :=
    hv.comp (continuous_id.prodMk (continuous_id.add continuous_const))
  have ht := hk.integrable_of_hasCompactSupport (μ := ν) (HasCompactSupport.of_compactSpace _)
  rw [show relative V z = (∫ x, V (x,x+z)).re from integral_re ht]
  exact (Complex.abs_re_le_norm _).trans (norm_integral_le_integral_norm _)

theorem cell_second_le : ∀ᵐ x ∂cellMeasure,
    squareSum x ≤ 4 * dist (torusProjection4 1 x) 0 ^ 2 := by
  refine (ae_restrict_mem (centeredFundamentalCell4_measurable 1)).mono fun x hx => ?_
  rw [rareCenteredProjection_dist_zero _ hx]
  have h (i : Fin 4) : (x i)^2 ≤ ‖x‖^2 := by
    rw [← sq_abs,← Real.norm_eq_abs]
    exact pow_le_pow_left₀ (norm_nonneg _) (norm_le_pi_norm x i) 2
  exact (Finset.sum_le_sum (s := Finset.univ) fun i _ => h i).trans_eq (by simp)

theorem cell_prices (hv : Continuous V) (hs : 0 < S) :
    (∫ x, |displacement V x| ∂cellMeasure) ≤ meanPrice V S ∧
    (∫ x, squareSum x * |displacement V x| ∂cellMeasure) ≤ 4*S*meanPrice V S := by
  let f (z : UnitTorus) := meanWeight S z * |relative V z|
  have hm := torusProjection4_centered_measurePreserving 1
  have hi : Integrable f := weighted_integrable hv S
  have hj : Integrable (fun x => f (torusProjection4 1 x)) cellMeasure :=
    (hm.integrable_comp hi.1).mpr hi
  have hp : (∫ x, f (torusProjection4 1 x) ∂cellMeasure) ≤ meanPrice V S := by
    have hu := integral_map hm.aemeasurable (show Measurable f from
      (continuous_meanWeight S).measurable.mul (relative_meas hv).abs).aestronglyMeasurable
    rw [hm.map_eq] at hu
    exact hu.symm.trans_le (relative_price hv hs)
  constructor
  · exact (integral_mono (displacement_integrable hv).abs hj fun x =>
      le_mul_of_one_le_left (abs_nonneg _) (one_le_meanWeight hs _)).trans hp
  · refine le_trans ?_ (mul_le_mul_of_nonneg_left hp (by positivity : 0 ≤ 4*S))
    rw [← integral_const_mul]
    apply integral_mono_ae (displacement_second hv) (hj.const_mul _)
    filter_upwards [cell_second_le] with x hx
    dsimp [displacement,f]
    rw [← mul_assoc]
    apply mul_le_mul_of_nonneg_right (hx.trans _) (abs_nonneg _)
    unfold meanWeight
    rw [mul_add,mul_one,mul_assoc, mul_div_cancel₀ _ hs.ne']
    exact le_add_of_nonneg_left (by positivity)

end Critical.Stay.Source
