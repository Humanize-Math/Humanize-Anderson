import Critical.TransitHeatDiscount

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance transitHeatExponentsInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 680000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {β N K B J : ℝ} {q : Plan β} {m : Method q.setup}
  {D : Set ℝ}
local notation "State" => Trajectory.Body
open MeanPath
local notation "Input" => ℝ × State × State
namespace Gauge
variable {A : ℝ} {s : Gauge W φ m B A} {w : Input} {j : ℕ}


namespace Room

private theorem probability_prices {β A : ℝ} (hb : 0 ≤ β) (ha : 0 ≤ A) :
    Real.sqrt (Real.exp (-β*A)) ≤ Real.exp (-(β/3)*A) ∧
    (Real.exp (-β*A))^(63/128:ℝ) ≤ Real.exp (-(β/3)*A) := by
  rw [Real.sqrt_eq_rpow,← Real.exp_mul,← Real.exp_mul,Real.exp_le_exp,Real.exp_le_exp]
  constructor <;> linarith only [mul_nonneg hb ha]

theorem local_discount (m : Method q.setup) (n d p : ℕ) :
    ∀ᶠ A in atTop, ∀ {s : Gauge W φ m B A} {j : ℕ}, j < s.grid.k →
      ∀ (v : Input) {D : ℝ}, 0 ≤ D →
      localPrice m v A D (Real.exp (2*A)) (heatReserve m) (Real.exp (-β*A)) (A^p) j d n ≤
        Real.exp (-(β/4)*A) * (‖kinetic v.2.1‖+D+1) := by
  let L : ℝ := 576^4
  have hL : 1 ≤ L := by norm_num [L]
  have hl := zero_lt_one.trans_le hL
  have hm := responseGain_nonneg m
  have hb := q.beta
  filter_upwards [reserve_price m,eventually_ge_atTop (1:ℝ),
    polynomial_margin (2*(n:ℝ)*responseGain m*L) (p+(8+3*d))
      (by linarith only [hb] : β/4 < β/3)] with A hr ha hp s j hj v D hd
  let a := Real.exp (-(β/3)*A)
  let t := L*A^(8+3*d)
  have ht : 1 ≤ t := one_le_mul_of_one_le_of_one_le hL (one_le_pow₀ ha)
  have hn := zero_lt_one.trans_le ha
  have hx : 0 ≤ a := (Real.exp_pos _).le
  obtain ⟨h₁,h₂⟩ := probability_prices hb.le hn.le
  let F := ‖kinetic v.2.1‖+D+1
  have hf : 0 ≤ F := by unfold F; positivity
  have hu : ‖kinetic v.2.1‖ * Real.sqrt (Real.exp (-β*A)) ≤ t*(‖kinetic v.2.1‖*a) :=
    (mul_le_mul_of_nonneg_left h₁ (norm_nonneg _)).trans (le_mul_of_one_le_left
      (mul_nonneg (norm_nonneg _) hx) ht)
  have hv := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h₂ hd) (zero_le_one.trans ht)
  have he := (hr (j:=j) ((Nat.cast_le.mpr hj).trans s.grid.count)).trans (le_mul_of_one_le_left hx ht)
  unfold localPrice wholePrice
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left (add_le_add (add_le_add hu hv) he) (by norm_num : (0:ℝ) ≤ 2))
    (mul_nonneg hm (pow_nonneg hn.le p))) (Nat.cast_nonneg n)).trans ?_
  refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_right hp hf)
  rw [pow_add A p]
  unfold t a
  ring

end Room


end Gauge
end Critical.Shield.Method.Vary
