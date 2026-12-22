import Critical.LoopMargin
import Critical.LoopTraceScale

/-! The two powers lost in the coarse off-diagonal estimate
are smaller than the available margin on the strip. -/
noncomputable section
namespace Critical.TwoLoop.Return.Difference
open Filter Set
open scoped Topology
set_option maxHeartbeats 160000
variable {a b A B t u η x y z r R M : ℝ}
open PAM4D FixedMass Modes MeasureTheory
local notation "X" => Coordinates 4
local notation "I" => Grid 4
variable {Q : KineticMatrix} {k d : I} {τ L T ε ℓ : ℝ}
variable (m : UnitTorusMollifier) {C N δ : ℝ}
variable {q D K b₀ : ℝ}

def reserve (C : ℝ) := 1073741824*(C+1)^2

theorem reserve_bounds (hc : 0 ≤ C) (hk : reserve C ≤ K) :
    4096*C ≤ K ∧ 131072*(C+1) ≤ K ∧ 1073741824*(C+1)^2 ≤ K := by
  unfold reserve at hk
  exact ⟨by linarith only [hk,hc,sq_nonneg C],by linarith only [hk,hc,sq_nonneg C],hk⟩

theorem small_square (hn : 1 ≤ N) (hd : δ ≤ 1/100)
    (hc : 0 ≤ C) (hk : reserve C ≤ K) (hq : q ≤ 64/N) :
    q*((C+1)*N^(1/8:ℝ))^2 ≤ K*N^(-δ)/16777216 := by
  have hp := zero_lt_one.trans_le hn
  calc
    _ ≤ 64/N*((C+1)*N^(1/8:ℝ))^2 := mul_le_mul_of_nonneg_right hq (sq_nonneg _)
    _ = 1073741824*(C+1)^2*N^((1/8:ℝ)+1/8-1)/16777216 := by
      rw [Real.rpow_sub_one hp.ne',Real.rpow_add hp]
      ring
    _ ≤ _ := by
      have hh := (reserve_bounds hc hk).2.2
      have hz := (show 0 ≤ reserve C by unfold reserve;positivity).trans hk
      exact div_le_div_of_nonneg_right (mul_le_mul hh
        (Real.rpow_le_rpow_of_exponent_le hn (by linarith only [hd])) (by positivity) hz)
        (by norm_num)

theorem small_mixed (hn : 1 ≤ N) (hd : δ ≤ 1/100)
    (hc : 0 ≤ C) (hk : reserve C ≤ K) :
    2/Real.sqrt N*((C+1)*N^(1/8:ℝ)) ≤ K*N^(-δ)/65536 := by
  have hp := zero_lt_one.trans_le hn
  calc
    _ = 131072*(C+1)*N^((1/8:ℝ)-1/2)/65536 := by
      rw [Real.rpow_sub hp,Real.sqrt_eq_rpow]
      ring
    _ ≤ _ := by
      have hh := (reserve_bounds hc hk).2.1
      have hz := (show 0 ≤ 131072*(C+1) by positivity).trans hh
      exact div_le_div_of_nonneg_right (mul_le_mul hh
        (Real.rpow_le_rpow_of_exponent_le hn (by linarith only [hd])) (by positivity) hz)
        (by norm_num)

end Critical.TwoLoop.Return.Difference
