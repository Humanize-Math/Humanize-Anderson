import Critical.AlarmTransportHeat
import Critical.AlarmTransportResmooth

/-! Scale gain for projected relative kernels. Only the physical
mass cancellation and first absolute moment are used, so neither
rotation invariance nor a pointwise kernel bound is required. -/
noncomputable section
namespace Critical.Shield.Alarm.Mass
open Filter MeasureTheory ProbabilityTheory PAM4D FixedMass Set
open scoped FixedMass InnerProductSpace Topology
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 920000

structure LocalizedCost (x A : ℝ) (u : UnitTorusL2) : Prop where
  size : volumeCost u ≤ A
  moment : firstMoment u ≤ Real.exp x * A

theorem spread_l1 {F : ℝ → UnitTorusL2} {x y : ℝ} (h : x ≤ y)
    (hs : ∀ ht : x < y, spread ht (F x) = F y) :
    volumeCost (F y) ≤ volumeCost (F x) := by
  rcases h.eq_or_lt with rfl|ht
  · exact le_rfl
  · rw [← hs ht]
    exact heat_l1 (elapsed_pos ht) _

theorem LocalizedCost.gain {F : ℝ → UnitTorusL2} {x A y : ℝ}
    (d : LocalizedCost x A (F x)) (h : x ≤ y) (hu : coeff (F x) 0 = 0)
    (hs : ∀ ht : x < y, spread ht (F x) = F y) :
    volumeCost (F y) ≤ 15368*A*Real.exp (x-y) := by
  have ha := (volumeCost_pos _).trans d.size
  rw [Real.exp_sub]
  rcases le_or_gt (Real.exp y) (2*Real.exp x) with he|he
  · refine (spread_l1 h hs).trans (d.size.trans ?_)
    rw [← mul_div_assoc,le_div_iff₀ (Real.exp_pos _)]
    linarith only [mul_le_mul_of_nonneg_left he ha,mul_nonneg ha (Real.exp_pos x).le]
  have hx : x < y := Real.exp_lt_exp.mp (by linarith only [he,Real.exp_pos x])
  have ht := elapsed_pos hx
  have hh : Real.exp y/4 ≤ Real.sqrt (elapsed x y) := by
    refine (Real.le_sqrt (by positivity) ht.le).mpr ?_
    have hw := pow_le_pow_left₀ (by positivity) he.le 2
    unfold elapsed radiusTime
    linarith only [hw,sq_nonneg (Real.exp x)]
  rw [← hs hx]
  refine (heat_zero_l1 ht _ hu).trans ((mul_le_mul_of_nonneg_left d.moment (by positivity)).trans ?_)
  refine (mul_le_mul_of_nonneg_right
    (div_le_div_of_nonneg_left (by positivity : (0:ℝ) ≤ 3842)
      (by positivity) hh) (mul_nonneg (Real.exp_pos _).le ha)).trans_eq ?_
  ring

end Critical.Shield.Alarm.Mass
