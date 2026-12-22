import Critical.TransitSparseSize

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance transitSparsePriceInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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
namespace Gauge.Shot
variable {Y : Type} [MeasurableSpace Y] {δ : ℝ}
  (a b : Contact Y δ) (z : Y)


namespace Sparse

def source (β A : ℝ) (v : Input) :=
  Real.exp ((β/100)*A)*(‖kinetic v.2.1‖+Real.exp (-A/9))

def price (β A y : ℝ) (v : Input) := source β A v * Real.exp (1+y/10)

theorem one_price {A y t x : ℝ} (v : Input) (ht : t = Real.exp (2*x)) (hx : x ≤ y) :
    source β A v / t * Real.exp ((12/5)*x+1)^(7/8:ℝ) ≤ price β A y v := by
  rw [ht,← Real.exp_mul,div_mul_eq_mul_div, mul_div_assoc,← Real.exp_sub,price]
  apply mul_le_mul_of_nonneg_left _ (by unfold source; positivity)
  rw [Real.exp_le_exp]
  linarith only [hx]

/-- Passing from two sixteenth moments to an expectation on an activated
cell leaves seven eighths of the probability exponent. After paying for
the inverse of the insertion time the remaining exponent is one tenth. -/
theorem absorb (L : ℝ) (hb : 0 < β) :
    ∀ᶠ A in atTop, ∀ {y : ℝ}, y ≤ -β*A → ∀ {H D : ℝ}, H ≤ L*A →
      D ≤ Real.exp (-A/9) → ∀ v : Input,
      D/Real.exp (2*y)^3 + H*price β A y v ≤ Rate v A (Real.exp (-A/9)) y := by
  filter_upwards [eventually_ge_atTop (32:ℝ),eventually_ge_atTop (100/β),
    eventually_ge_atTop (L/(β/128)^2)] with A ha hu hl y hy H D hH hD v
  have ha₀ : 0 < A := by linarith
  have hy₀ : y ≤ 0 := by linarith only [hy,mul_pos hb ha₀]
  have hc : H ≤ Real.exp (β*A/64) := by
    refine hH.trans ?_
    have ht := mul_le_mul_of_nonneg_right ((div_le_iff₀ (by positivity)).mp hl) ha₀.le
    have hh : β*A/128 ≤ Real.exp (β*A/128) := by
      linarith only [Real.add_one_le_exp (β*A/128)]
    refine le_trans (b := (β*A/128)^2) (by linarith only [ht])
      ((pow_le_pow_left₀ (by positivity) hh 2).trans_eq ?_)
    rw [← Real.exp_nat_mul]
    norm_num
    ring_nf
  have h₀ : H*price β A y v ≤ (‖kinetic v.2.1‖+Real.exp (-A/9))*Real.exp (y/16) := by
    unfold price source
    have hb' : (100:ℝ) ≤ A*β := (div_le_iff₀ hb).mp hu
    have he : Real.exp ((β/100)*A) * H * Real.exp (1+y/10) ≤ Real.exp (y/16) := by
      refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hc
        (Real.exp_pos ((β/100)*A)).le) (by positivity)).trans ?_
      rw [← Real.exp_add,← Real.exp_add,Real.exp_le_exp]
      linarith only [hb',hy]
    exact le_trans (le_of_eq (by ring)) (mul_le_mul_of_nonneg_left he (by positivity : 0 ≤ ‖kinetic v.2.1‖+Real.exp (-A/9)))
  refine (add_le_add (div_le_div_of_nonneg_right hD (by positivity)) h₀).trans ?_
  unfold Rate
  have hd : Real.exp (-A/9)*Real.exp (y/16) ≤ Real.exp (-A/9)/Real.exp (2*y)^3 := by
    rw [le_div_iff₀ (by positivity),← Real.exp_nat_mul,← Real.exp_add,← Real.exp_add,Real.exp_le_exp]
    norm_num
    linarith
  have he : 2*Real.exp (-A/9) ≤ Real.exp (A/32)*(Real.exp (-A/9)+Real.exp (-2*A)) :=
    mul_le_mul (by linarith only [ha,Real.add_one_le_exp (A/32)])
      (by linarith only [Real.exp_pos (-2*A)]) (by positivity) (by positivity)
  have hr := div_le_div_of_nonneg_right he (by positivity : 0 ≤ Real.exp (2*y)^3)
  rw [mul_div_assoc] at hr
  linarith only [hd,hr]

end Sparse


end Gauge.Shot
end Critical.Shield.Method.Vary
