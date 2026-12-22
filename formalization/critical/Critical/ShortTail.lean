import Critical.ShortSides
import Critical.ShortWeights

/-! The cutoff error after removing the heat factors. The large
terminal resolvent is paid for by a fourth power of the radius ratio. -/
noncomputable section
namespace Critical.ShortTest.ShortAt
open FixedMass PAM4D MeasureTheory Modes Readout
open scoped FixedMass InnerProductSpace
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 420000
set_option synthInstance.maxHeartbeats 160000

private theorem pay_truncate {d w N δ K : ℝ} (hd : 0 < d) (hw : 0 < w)
    (hn : 1 ≤ N) (hp : Paid N K δ w d)
    (hk : 4 ≤ K) (hk' : 4/(10*δ) ≤ K) :
    ((d/w)^2/(10*δ)+(N^(1/50:ℝ))^2)*K*((w/d)^4/K^2) ≤ w/d := by
  have hn' := zero_lt_one.trans_le hn
  have hk₀ : 0 < K := by linarith
  have hi : N⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hn
  have hv : w/d ≤ N⁻¹ := hp.1.trans (by
    linarith only [pow_le_of_le_one (inv_nonneg.mpr hn'.le) hi
      (by decide : (2:ℕ) ≠ 0),sq_nonneg N⁻¹])
  have ht : N^(1/50:ℝ) ≤ d/w := by
    refine (show N^(1/50:ℝ) ≤ N from (Real.rpow_le_rpow_of_exponent_le hn (by norm_num : (1:ℝ)/50 ≤ 1)).trans_eq (Real.rpow_one N)).trans ?_
    rw [le_div_iff₀ hw,mul_comm]
    rw [div_le_iff₀ hd,inv_mul_eq_div,le_div_iff₀ hn'] at hv
    exact hv
  have he : 1/(10*δ) + 1 ≤ K := by
    linarith only [hk,hk',show 4/(10*δ) = 4*(1/(10*δ)) by ring]
  have hr : (d/w)^2/(10*δ)+(N^(1/50:ℝ))^2 ≤ (d/w)^2*K := by
    refine (add_le_add le_rfl (pow_le_pow_left₀ (by positivity) ht 2)).trans ?_
    rw [show (d/w)^2/(10*δ)+(d/w)^2 = (d/w)^2*(1/(10*δ)+1) by ring]
    exact mul_le_mul_of_nonneg_left he (sq_nonneg _)
  refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hr hk₀.le)
    (show 0 ≤ (w/d)^4/K^2 by positivity)).trans ?_
  rw [show (d/w)^2*K*K*((w/d)^4/K^2) = (w/d)^2 by field_simp; ring]
  exact pow_le_of_le_one (by positivity) (hv.trans hi) (by decide)

namespace Truncation

variable {Q B P : UnitTorusOperator} {v u : UnitTorusL2}

private theorem cheap (hq : ‖Q‖ ≤ 1) (v : UnitTorusL2) : ‖Q v‖ ≤ ‖v‖ :=
  (Q.le_opNorm _).trans (mul_le_of_le_one_left (norm_nonneg _) hq)

private theorem thrice (hq : ‖Q‖ ≤ 1) (v : UnitTorusL2) : ‖Q (Q (Q v))‖ ≤ ‖v‖ :=
  ((cheap hq _).trans (cheap hq _)).trans (cheap hq _)

private theorem point (ha : Q^4 = P) (v : UnitTorusL2) :
    P v = Q (Q (Q (Q v))) := by
  rw [← ha,show Q^4 = Q^2*Q^2 from pow_add Q 2 2,sq]
  rfl

theorem error (ha : Q^4 = P) (hq : ‖Q‖ ≤ 1) :
    ‖P v - Sides.T Q B u‖ ≤ ‖Q v - B u‖ := by
  rw [point ha v]
  have he := thrice hq (Q v - B u)
  simp only [map_sub] at he
  exact he

theorem norm (ha : Q^4 = P) (hq : ‖Q‖ ≤ 1) : ‖P v‖ ≤ ‖Q v‖ := by
  rw [point ha v]
  exact thrice hq _

theorem cutoff (hq : ‖Q‖ ≤ 1) : ‖Sides.T Q B u‖ ≤ ‖B u‖ := thrice hq _

end Truncation

variable {Ω : Type*} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {φ : UnitTorusMollifier}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {N D ξ a w : ℝ} {b : Record.Band φ W N D ξ a}
  (y : ShortAt b w)
  (hw : 0 < w) (h₁ : w ≤ 1) (z : Record.Box)


local notation "d₀" => y.random hw h₁ z
local notation "δ₀" => Real.exp (-(b.β*N))
local notation "Q₀" => HeatVectors.quarter w z

structure Tail (ω : Ω × ℝ) (B : UnitTorusOperator) (u : UnitTorusL2) (K : ℝ) where
  cut : ‖B u‖ ≤ ‖Q₀ ((d₀).V ω (d₀).ψ)‖
  far : ‖Q₀ ((d₀).V ω (d₀).ψ) - B u‖ ≤ (w/δ₀)^4/K^2

variable {y hw h₁ z} {ω : Ω × ℝ} {B : UnitTorusOperator} {u : UnitTorusL2} {K : ℝ}
  (t : y.Tail hw h₁ z ω B u K)

theorem initial_bound (hfix : ‖Q₀ ((d₀).V ω (d₀).ψ)‖ ≤ K/2) (hk : Real.sqrt heatC ≤ K/2) :
    ‖(d₀).f + (d₀).P ((d₀).V ω (d₀).ψ)‖ ≤ K := by
  have hf : ‖(d₀).f‖ ≤ K/2 :=
    (Real.le_sqrt_of_sq_le ((heatFamily hw h₁).size z)).trans hk
  have he := (Truncation.norm (v := (d₀).V ω (d₀).ψ)
    (HeatVectors.quarter_four hw z) (HeatVectors.quarter_norm _ _)).trans hfix
  exact (norm_add_le _ _).trans ((add_le_add hf he).trans_eq (add_halves _))

include t in
theorem Tail.truncate (hfix : ‖Q₀ ((d₀).V ω (d₀).ψ)‖ ≤ K/2) (hk : 4 ≤ K) (hk' : 4/(10*b.layers.δ) ≤ K)
    (hp : Paid N K b.layers.δ w δ₀) :
    ‖(d₀).R ω-(d₀).K'‖ *
      (‖(d₀).P ((d₀).V ω (d₀).ψ)‖ + ‖Sides.T Q₀ B u‖) *
      ‖(d₀).P ((d₀).V ω (d₀).ψ) - Sides.T Q₀ B u‖ ≤ w/δ₀ := by
  have hn := zero_lt_one.trans_le b.param.hn
  have hd := b.layers.aux.1
  have hK : 0 ≤ K := by linarith
  have hq := HeatVectors.quarter_norm w z
  have ha := HeatVectors.quarter_four hw z
  have hf := (Truncation.norm (v := (d₀).V ω (d₀).ψ) ha hq).trans hfix
  have hu := (Truncation.cutoff (B := B) (u := u) hq).trans (t.cut.trans hfix)
  have he := (Truncation.error (B := B) (u := u) (v := (d₀).V ω (d₀).ψ) ha hq).trans t.far
  have hm : 1 ≤ N^(1/50:ℝ) := Real.one_le_rpow b.param.hn (by norm_num)
  have hr := (norm_sub_le _ _).trans (add_le_add (y.R_size hw h₁ z ω)
    (HeatVectors.upper_norm hw hm z))
  have hl := mul_le_mul hr ((add_le_add hf hu).trans_eq (add_halves K)) (by positivity)
    (by positivity)
  exact (mul_le_mul hl he (norm_nonneg _) (by positivity)).trans
    (pay_truncate (Real.exp_pos _) hw b.param.hn hp hk hk')

end Critical.ShortTest.ShortAt
