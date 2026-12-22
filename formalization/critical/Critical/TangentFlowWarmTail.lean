import Critical.TangentFlowGuardTerms


noncomputable section
namespace Critical.Tangent.Cubic
open PAM4D FixedMass MeasureTheory Modes Filter Topology
open scoped FixedMass InnerProductSpace ComplexConjugate
local instance ovNextFlowWarmTailFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 320000
local notation "I" => PAM4D.Grid 4
variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}
variable {t : ℝ} {a : RealAxis.HeatSymbol}

open Shield.Alarm.Mass (radiusTime multiplier multiplier_pos pos)

namespace Warm
local notation "H" => UnitTorusL2
local notation "e" => torusOperatorMode 1
variable {s : ℝ} {k : I}

/-! Coarse price of the high-frequency tail of the mean derivative.
Bessel's inequality avoids any dependence on the number of internal modes. -/
theorem wave_cross (u : Finset I) (X Y : H) :
    (∑ l ∈ u, ‖⟪e l,X⟫_ℂ‖*‖⟪e l,Y⟫_ℂ‖) ≤ ‖X‖*‖Y‖ := by
  refine le_of_sq_le_sq ?_ (by positivity)
  rw [mul_pow]
  exact (Finset.sum_mul_sq_le_sq_mul_sq _ _ _).trans
    (mul_le_mul ((torusOperatorMode_orthonormal 1).sum_inner_products_le X)
      ((torusOperatorMode_orthonormal 1).sum_inner_products_le Y)
      (Finset.sum_nonneg fun _ _ => sq_nonneg _) (sq_nonneg _))

theorem connector_fee (a : RealAxis.HeatSymbol) (t : ℝ) (k l : I) :
    multiplier a t l * (9 * spread (radiusTime t) k l)^2 ≤
      2592*radiusTime t*spread (radiusTime t) k k := by
  let s := radiusTime t
  have hs : 0 < s := pos _
  have hn : 0 ≤ frequency l := squareSum_nonneg _
  have hl := a.lower l
  have he : 1+s*frequency l ≤ 4*Real.exp (s*frequency l/4) := by
    linarith only [Real.add_one_le_exp (s*frequency l/4)]
  have he' : Real.exp (-s*a.ω l) * (1+s*frequency l)^2 ≤ 16 := by
    refine (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) he 2)
      (Real.exp_pos _).le).trans ?_
    rw [mul_pow,mul_left_comm,← Real.exp_nat_mul,← Real.exp_add]
    refine le_trans (mul_le_of_le_one_right (by norm_num) (Real.exp_le_one_iff.mpr ?_))
      (by norm_num)
    push_cast
    change 1 + frequency l ≤ 2*a.ω l at hl
    linarith only [mul_le_mul_of_nonneg_left hl hs.le,hs]
  unfold spread multiplier freeHeatSymbol
  refine le_trans (le_of_eq ?_)
    ((mul_le_mul_of_nonneg_left he' (by positivity : 0 ≤ 162*s*(1+s*frequency k)^2)).trans_eq
      (by unfold s;ring))
  unfold s;ring

theorem channel_pair (k : I) (X Y : H) (f g : I → ℂ)
    (hu : ∀ l, ‖f l‖ ≤ 9 * spread (radiusTime t) k l * ‖⟪e l,X⟫_ℂ‖)
    (hv : ∀ l, ‖g l‖ ≤ 9 * spread (radiusTime t) k l * ‖⟪e l,Y⟫_ℂ‖)
    (u : Finset I) :
    ‖∑ l ∈ u, coeff a t l*(f l*g l)‖ ≤
      2592*radiusTime t*spread (radiusTime t) k k * (‖X‖*‖Y‖) := by
  have ht := pos t
  have hm : 0 ≤ spread (radiusTime t) k k := mul_self_nonneg _
  refine (norm_sum_le _ _).trans (le_trans ?_
    (mul_le_mul_of_nonneg_left (wave_cross u X Y) (by positivity)))
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun l _ => ?_
  rw [norm_mul,norm_mul,coeff,Complex.norm_real,Real.norm_of_nonneg (multiplier_pos _ _ _).le]
  refine (mul_le_mul_of_nonneg_left (mul_le_mul (hu l) (hv l) (norm_nonneg _)
    ((norm_nonneg _).trans (hu l))) (multiplier_pos _ _ _).le).trans ?_
  refine le_trans (le_of_eq ?_)
    (mul_le_mul_of_nonneg_right (connector_fee a t k l) (by positivity))
  ring

end Warm

end Critical.Tangent.Cubic
