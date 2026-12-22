import Critical.AlarmMassTrace
import Critical.AlarmMassPairings

/-! Exact formulas on the torus before taking any continuum limit. -/
noncomputable section
namespace Critical.Shield.Alarm.Mass
open Filter MeasureTheory PAM4D FixedMass Finset Modes Set Real
open scoped FixedMass Topology
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 850000

variable (a : RealAxis.HeatSymbol) (x : ℝ)

def edgeFunction (u : ℝ) :=
  2*radiusTime x^2 * heatTrace a (u*radiusTime x)

theorem edge_mode (k : Grid 4) :
    (∫ u in Ioc (1:ℝ) 2, 2*radiusTime x^2 * freeHeatSymbol (u*radiusTime x) (a.ω k)) =
    multiplier a x k * link a x k := by
  let t := radiusTime x
  let p := a.ω k
  have ht : 0 < t := pos x
  have hp : 0 < p := a.pos k
  rw [← intervalIntegral.integral_of_le (by norm_num : (1:ℝ) ≤ 2),
    intervalIntegral.integral_const_mul]
  have h (u : ℝ) : freeHeatSymbol (u*t) p = Real.exp ((-t*p)*u) := by
    unfold freeHeatSymbol
    congr 1
    ring
  change 2*t^2*(∫ u in (1:ℝ)..2, freeHeatSymbol (u*t) p) =
    2*t * freeHeatSymbol t p * cutoffGreenSymbol t p
  simp_rw [h]
  apply mul_left_cancel₀ (show -t*p ≠ 0 from mul_ne_zero (neg_ne_zero.mpr ht.ne') hp.ne')
  rw [mul_left_comm,intervalIntegral.mul_integral_comp_mul_left,integral_exp,mul_one,
    mul_two,Real.exp_add,cutoffGreenSymbol,freeHeatSymbol]
  field_simp
  ring

theorem edge_integral :
    edge a x = ∫ u in Ioc (1:ℝ) 2, edgeFunction a x u := by
  let t := radiusTime x
  let F (k : Grid 4) (u : ℝ) := 2*t^2 * freeHeatSymbol (u*t) (a.ω k)
  let G (k : Grid 4) := 2*t^2 * freeHeatSymbol t (a.ω k)
  have ht : 0 < t := pos x
  have hs : Summable G := (heat_summable ht a).mul_left _
  have hu : HasSum (fun k => ∫ u in Ioc (1:ℝ) 2, F k u)
      (∫ u in Ioc (1:ℝ) 2, edgeFunction a x u) := by
    refine hasSum_integral_of_dominated_convergence (F := F)
      (fun k _ => G k) (fun k => (show Continuous (F k) by unfold F freeHeatSymbol; fun_prop).aestronglyMeasurable)
      ?_ (.of_forall fun _ => hs) (integrable_const _) ?_
    · intro k
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with u hu
      have hh := le_mul_of_one_le_left ht.le hu.1.le
      rw [Real.norm_of_nonneg (mul_nonneg (by positivity) (Real.exp_pos _).le : 0 ≤ F k u)]
      exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
        (mul_le_mul_of_nonneg_right (neg_le_neg hh) (a.pos k).le)) (by positivity)
    · filter_upwards [ae_restrict_mem measurableSet_Ioc] with u hu
      have hp := zero_lt_one.trans hu.1
      exact ((heat_summable (mul_pos hp ht) a).hasSum.mul_left (2*t^2))
  refine HasSum.tsum_eq (hu.congr_fun ?_)
  intro k
  exact (edge_mode a x k).symm

theorem zero_integral :
    edge₀ a x = 2 * normalized a (radiusTime x) * (link a x 0/radiusTime x) := by
  have ht := pos x
  unfold edge₀ multiplier normalized heatTrace
  rw [tsum_mul_right,tsum_mul_left]
  field_simp
  ring

theorem link_bounds (k : Grid 4) :
    freeHeatSymbol (radiusTime x) (a.ω k) ≤ link a x k/radiusTime x ∧
    link a x k/radiusTime x ≤ 1 := by
  have hp := a.pos k
  have ht := pos x
  refine ⟨?_,(div_le_one ht).mpr (cutoffGreenSymbol_le_time hp)⟩
  rw [link,cutoffGreenSymbol,le_div_iff₀ ht,le_div_iff₀ hp,freeHeatSymbol,neg_mul,
    Real.exp_neg,le_sub_iff_add_le]
  field_simp
  exact (div_le_one (Real.exp_pos _)).mpr (Real.add_one_le_exp _)

end Critical.Shield.Alarm.Mass
