import Critical.FastThetaRate

noncomputable section
namespace Critical.LinearFlow.Meter.Trace
open Set MeasureTheory Filter Topology PAM4D FixedMass Shield.Alarm.Mass
open scoped FixedMass
local instance fastThetaScaleOne : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 470000
local notation "I" => Grid 4
variable {s t x y h A B : ℝ} {a L : Coordinates.Kinetic}

theorem scale_rate (ht : 0 < t) (hu : t ≤ 1/4) (hx : |x| ≤ 1/2) :
    |t^2*scalarTrace ((1+x)*t) - (1-2*x)*continuum| ≤
      2*traceCost*t + 16*continuum*x^2 := by
  let c := 1+x
  have hc : 1/2 ≤ c := by unfold c; linarith only [(abs_le.mp hx).1]
  have hp : 0 < c := lt_of_lt_of_le (by norm_num) hc
  have hh : c*t ≤ 1 := by
    have hc' : c ≤ 2 := by unfold c; linarith only [(abs_le.mp hx).2]
    exact (mul_le_mul hc' hu ht.le (by norm_num)).trans (by norm_num)
  have he := trace_rate (mul_pos hp ht) hh
  have h₁ : |t^2*scalarTrace (c*t) - continuum/c^2| ≤ 2*traceCost*t := by
    have hr := traceCost_positive
    rw [show t^2*scalarTrace (c*t) - continuum/c^2 =
      ((c*t)^2*scalarTrace (c*t)-continuum)/c^2 by field_simp; ring,abs_div,
      abs_of_pos (sq_pos_of_pos hp),div_le_iff₀ (sq_pos_of_pos hp)]
    exact he.trans ((le_of_eq (show traceCost*(c*t) = traceCost*t*c*1 by ring)).trans
      ((mul_le_mul_of_nonneg_left (show 1 ≤ 2*c by unfold c; linarith only [(abs_le.mp hx).1])
        (by positivity : 0 ≤ traceCost*t*c)).trans_eq (by ring)))
  have h₂ : |continuum/c^2 - (1-2*x)*continuum| ≤ 16*continuum*x^2 := by
    have hm : 1/4 ≤ c^2 := by nlinarith only [hc]
    have hn : 0 ≤ 3+2*x := by linarith only [(abs_le.mp hx).1]
    have hr : 3+2*x ≤ 16*c^2 := (show 3+2*x ≤ 4 by linarith only [(abs_le.mp hx).2]).trans
      ((le_of_eq (show (4:ℝ) = 16*(1/4) by norm_num)).trans (mul_le_mul_of_nonneg_left hm (by norm_num)))
    have h₀ := continuum_pos
    rw [show continuum/c^2 - (1-2*x)*continuum = continuum*x^2*(3+2*x)/c^2 by
      field_simp; unfold c; ring,abs_of_nonneg (by positivity),div_le_iff₀ (sq_pos_of_pos hp)]
    exact (mul_le_mul_of_nonneg_left hr (by positivity : 0 ≤ continuum*x^2)).trans_eq (by ring)
  exact (abs_sub_le _ (continuum/c^2) _).trans (add_le_add h₁ h₂)

def radical (t : ℝ) (k : I) := t * massiveFrequency 1 k * freeHeatSymbol t (massiveFrequency 1 k)
def radicalSum (t : ℝ) := ∑' k : I, radical t k

theorem radical_sum (ht : 0 < t) : Summable (radical t) := by
  refine Summable.of_nonneg_of_le ?_ ?_ ((heat_sum (half_pos ht) 1).mul_left 2)
  · intro k
    unfold radical freeHeatSymbol
    have := massiveFrequency_pos zero_lt_one k
    positivity
  intro k
  let a := massiveFrequency 1 k
  have he : t*a ≤ 2*Real.exp (t*a/2) := by linarith only [Real.add_one_le_exp (t*a/2)]
  refine (mul_le_mul_of_nonneg_right he (Real.exp_pos (-t*a)).le).trans_eq ?_
  rw [mul_assoc,← Real.exp_add,show t*a/2 + -t*a = -(t/2)*a by ring]
  rfl

theorem tangency (ht : 0 < t) (hx : |x| ≤ 1/2) :
    scalarTrace t - x*radicalSum t ≤ scalarTrace ((1+x)*t) := by
  have hc : 0 < 1+x := by linarith only [(abs_le.mp hx).1]
  unfold radicalSum scalarTrace
  rw [← tsum_mul_left,← (heat_sum ht 1).tsum_sub ((radical_sum ht).mul_left x)]
  refine Summable.tsum_le_tsum ?_ ((heat_sum ht 1).sub ((radical_sum ht).mul_left x))
    (heat_sum (mul_pos hc ht) 1)
  intro k
  let p := massiveFrequency 1 k
  have he := mul_le_mul_of_nonneg_right (Real.add_one_le_exp (-x*t*p)) (Real.exp_pos (-t*p)).le
  rw [←Real.exp_add,show -x*t*p + -t*p = -((1+x)*t)*p by ring] at he
  exact (le_of_eq (show Real.exp (-t*p) - x*(t*p*Real.exp (-t*p)) =
    (-x*t*p+1)*Real.exp (-t*p) by ring)).trans he

end Critical.LinearFlow.Meter.Trace

