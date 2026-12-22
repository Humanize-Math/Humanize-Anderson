import Critical.TangentFlowStencilForce
import Critical.TangentThirdDuhamel


noncomputable section
namespace Critical.Tangent.Cubic
open PAM4D FixedMass MeasureTheory Modes Filter Topology
open scoped FixedMass InnerProductSpace ComplexConjugate
local instance ovNextFlowExponentFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 320000
local notation "I" => PAM4D.Grid 4
variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}
variable {t : ℝ} {a : RealAxis.HeatSymbol}

open Shield.Alarm.Mass (radiusTime multiplier multiplier_pos pos)

/-! Uniformly absorb the fourth-degree flow polynomial and the mean
increment coefficient. The exponent is independent of the mesh size. -/

variable {D L r : ℝ}

theorem bill_small (hr : 10000000000 ≤ r) (ht : Stay.traceMass ≤ r)
    (hd : 0 ≤ D) (hl : 0 ≤ L) (hd' : D ≤ r) (hl' : L ≤ r) :
    billFactor D L ≤ r^8 ∧ L * pairCost (2048*D) ≤ r^8 := by
  have hp : 1 ≤ r := by linarith
  have h₀ : 0 < r := zero_lt_one.trans_le hp
  have hn := Stay.traceMass_nonneg
  have h₁ : 1 ≤ r^2 := one_le_pow₀ hp
  have h₂ : r^2 ≤ r^4 := pow_le_pow_right₀ hp (by decide)
  have h₃ : 1 ≤ r^3 := one_le_pow₀ hp
  have h₄ : r ≤ r^2 := le_self_pow₀ hp (by decide)
  have h₅ : 10000000000*r^5 ≤ r^8 := by
    rw [show r^8 = r^3*r^5 by ring]
    exact mul_le_mul_of_nonneg_right (hr.trans (le_self_pow₀ hp (by decide))) (by positivity)
  have hf : flowCost D ≤ 1000*r^2 := by
    unfold flowCost loopCost
    have hh := mul_le_mul ht hd' hd h₀.le
    have hq := pow_le_pow_left₀ hd hd' 2
    linarith
  have hf' := zero_le_one.trans (flowCost_one hd)
  have hv : varianceCost D L ≤ 300000*r^4 := by
    unfold varianceCost covarianceCost
    have hh := mul_le_mul ht
      (add_le_add h₃ (mul_le_mul hl' hf hf' h₀.le)) (by positivity) h₀.le
    have hq := (pow_le_pow_left₀ hd hd' 2).trans h₂
    linarith
  constructor
  · have hh : flowCost D + varianceCost D L ≤ 10000000000*r^4 := by linarith
    unfold billFactor
    exact (mul_le_mul hl' hh (add_nonneg hf' (zero_le_one.trans
      (varianceCost_one hd hl))) h₀.le).trans ((le_of_eq (by ring)).trans h₅)
  · have hh : pairCost (2048*D) ≤ 10000000000*r^4 := by
      unfold pairCost
      have hh := mul_le_mul ht hd' hd h₀.le
      linarith
    exact (mul_le_mul hl' hh (by unfold pairCost; positivity) h₀.le).trans
      ((le_of_eq (by ring)).trans h₅)

def tinyCost (N : ℝ) := N^(1/40000:ℝ)

def Afford (N : ℝ) : Prop :=
  ∀ D L : ℝ, 0 ≤ D → 0 ≤ L → D ≤ tinyCost N → L ≤ tinyCost N →
    billFactor D L ≤ N^(1/5000:ℝ) ∧ L * pairCost (2048*D) ≤ N^(1/5000:ℝ)

theorem afford : ∀ᶠ N in atTop, Afford N := by
  have h : Tendsto tinyCost atTop atTop :=
    tendsto_rpow_atTop (by norm_num : (0:ℝ)<1/40000)
  filter_upwards [h.eventually (eventually_ge_atTop 10000000000),
    h.eventually (eventually_ge_atTop Stay.traceMass),eventually_ge_atTop 0]
    with N hn ht h₀
  intro D L hd hl hd' hl'
  have he : tinyCost N ^ 8 = N^(1/5000:ℝ) := by
    rw [tinyCost,← Real.rpow_mul_natCast h₀]
    norm_num
  rw [← he]
  exact bill_small hn ht hd hl hd' hl'

end Critical.Tangent.Cubic
