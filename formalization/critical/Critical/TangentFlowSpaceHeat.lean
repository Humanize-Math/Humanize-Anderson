import Critical.TangentFlowWarmLift


noncomputable section
namespace Critical.Tangent.Cubic
open PAM4D FixedMass MeasureTheory Modes Filter Topology
open scoped FixedMass InnerProductSpace ComplexConjugate
local instance ovNextFlowSpaceHeatFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 320000
local notation "I" => PAM4D.Grid 4
variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}
variable {t : ℝ} {a : RealAxis.HeatSymbol}

open Shield.Alarm.Mass (radiusTime multiplier multiplier_pos pos)

namespace Warm
local notation "H" => UnitTorusL2
local notation "e" => torusOperatorMode 1
variable {s : ℝ} {k : I}


/-- Half of the connector need not be discarded in the high-frequency estimate.
    Retain time S/16 on each incoming column before applying Bessel. -/
def wash (t : ℝ) (X : H) :=
  torusFourierHeat (radiusTime t/16) (div_nonneg (pos _).le (by norm_num)) X

theorem wash_cost (t : ℝ) (k : I) (X : H) :
    ‖⟪e k,wash t X⟫_ℂ‖ = Real.exp (-(radiusTime t/16) * frequency k) * ‖⟪e k,X⟫_ℂ‖ := by
  have he : ⟪e k,wash t X⟫_ℂ =
      (Real.exp (-(radiusTime t/16)*frequency k):ℂ) * ⟪e k,X⟫_ℂ := by
    rw [← torusOperatorFourierBasis_apply,← HilbertBasis.repr_apply_apply,
      ← HilbertBasis.repr_apply_apply,wash,torusFourierHeat_repr,torusHeatSymbol,neg_mul,
      Complex.ofReal_exp,Complex.ofReal_neg]
    rfl
  rw [he,norm_mul,Complex.norm_real,Real.norm_of_nonneg (Real.exp_pos _).le]

theorem wash_fee (a : RealAxis.HeatSymbol) (t : ℝ) (k l : I) :
    multiplier a t l * (9 * spread (radiusTime t) k l)^2 ≤
      2592*radiusTime t*spread (radiusTime t) k k *
        Real.exp (-(radiusTime t/16)*frequency l)^2 := by
  let s := radiusTime t
  have hs : 0 < s := pos _
  have hn : 0 ≤ frequency l := squareSum_nonneg _
  have hl : 1 + frequency l ≤ 2*a.ω l := a.lower l
  have he : 1+s*frequency l ≤ 4*Real.exp (s*frequency l/6) := by
    have hu := pow_le_pow_left₀ (by positivity : 0 ≤ s*frequency l/12+1)
      (Real.add_one_le_exp (s*frequency l/12)) 2
    rw [sq (Real.exp _),← Real.exp_add,show s*frequency l/12+s*frequency l/12 =
      s*frequency l/6 by ring] at hu
    linarith only [hu,sq_nonneg (s*frequency l-6)]
  have he' : Real.exp (-s*a.ω l) * (1+s*frequency l)^2 ≤
      16*Real.exp (-(s/16)*frequency l)^2 := by
    refine (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) he 2)
      (Real.exp_pos _).le).trans ?_
    rw [mul_pow,mul_left_comm,← Real.exp_nat_mul,← Real.exp_add,← Real.exp_nat_mul]
    norm_num
    linarith only [mul_le_mul_of_nonneg_left hl hs.le,hs,mul_nonneg hs.le hn]
  unfold spread multiplier freeHeatSymbol
  refine le_trans (le_of_eq ?_)
    ((mul_le_mul_of_nonneg_left he' (by positivity : 0 ≤ 162*s*(1+s*frequency k)^2)).trans_eq
      (by unfold s;ring))
  unfold s;ring

theorem washed_pair (k : I) (X Y : H) (f g : I → ℂ)
    (hu : ∀ l, ‖f l‖ ≤ 9 * spread (radiusTime t) k l * ‖⟪e l,X⟫_ℂ‖)
    (hv : ∀ l, ‖g l‖ ≤ 9 * spread (radiusTime t) k l * ‖⟪e l,Y⟫_ℂ‖)
    (u : Finset I) :
    ‖∑ l ∈ u, Cubic.coeff a t l*(f l*g l)‖ ≤
      2592*radiusTime t*spread (radiusTime t) k k * (‖wash t X‖*‖wash t Y‖) := by
  have ht := pos t
  have hm : 0 ≤ spread (radiusTime t) k k := mul_self_nonneg _
  refine (norm_sum_le _ _).trans (le_trans ?_
    (mul_le_mul_of_nonneg_left (wave_cross u (wash t X) (wash t Y)) (by positivity)))
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun l _ => ?_
  rw [norm_mul,norm_mul,Cubic.coeff,Complex.norm_real,Real.norm_of_nonneg (multiplier_pos _ _ _).le]
  refine (mul_le_mul_of_nonneg_left (mul_le_mul (hu l) (hv l) (norm_nonneg _)
    ((norm_nonneg _).trans (hu l))) (multiplier_pos _ _ _).le).trans ?_
  rw [wash_cost,wash_cost]
  refine le_trans (le_of_eq ?_) ((mul_le_mul_of_nonneg_right (wash_fee a t k l)
    (by positivity : 0 ≤ ‖⟪e l,X⟫_ℂ‖*‖⟪e l,Y⟫_ℂ‖)).trans_eq (by ring))
  ring

end Warm

end Critical.Tangent.Cubic
