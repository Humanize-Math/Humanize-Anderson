import Critical.AlarmForceTree

/-! Explicit slack powers for the order-five truncation. Here u=N^(-1/8),
so u^7 controls the mean and covariance, u^15 the third cumulant and
u^19 the fourth cumulant. The decaying initial layer is kept separate. -/
noncomputable section
namespace Critical.Shield.Alarm.Mass.Force
open Filter MeasureTheory PAM4D FixedMass
open scoped FixedMass Topology
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 620000

variable {N u v : ℝ}

def small (N : ℝ) := (Real.sqrt (fourthRoot N))⁻¹

theorem small_tendsto : Tendsto small atTop (𝓝 0) :=
  (show Tendsto (fun n => Real.sqrt (fourthRoot n)) atTop atTop from
    tendsto_atTop.2 (fun r => (fourthRoot_top.eventually (eventually_ge_atTop (r^2))).mono
      (fun _ h => Real.le_sqrt_of_sq_le h))).inv_tendsto_atTop

theorem small_pos (N : ℝ) : 0 < small N :=
  inv_pos.mpr (Real.sqrt_pos.mpr (Real.exp_pos _))

theorem small_le (hn : 1 ≤ N) : small N ≤ 1 :=
  inv_le_one_of_one_le₀ (Real.one_le_sqrt.mpr (fourthRoot_ge hn))

theorem small_sizes (hp : 0 ≤ u) (hu : u ≤ 1) (hv : 0 ≤ v) :
    Sizes (u^7) (u^7) (u^11+u^7*v) (u^15) (u^19) (u^14) (2*(u^18+u^14*v)) := by
  have he : u^18 ≤ 2*(u^18+u^14*v) := by
    linarith only [show 0 ≤ u^18 by positivity,show 0 ≤ u^14*v by positivity]
  refine ⟨by positivity,by positivity,by positivity,by positivity,by positivity,
    pow_le_pow_of_le_one hp hu (by decide),by rw [← pow_add],?_,?_,?_⟩
  · exact (pow_le_pow_of_le_one hp hu (by decide : 18 ≤ 19)).trans he
  · rw [← pow_add]
    exact (pow_le_pow_of_le_one hp hu (by decide : 18 ≤ 7+15)).trans he
  · exact le_of_eq (by ring)

theorem small_two (N : ℝ) : small N ^ 2 = (fourthRoot N)⁻¹ := by
  rw [small,inv_pow,Real.sq_sqrt (show 0 ≤ fourthRoot N from (Real.exp_pos _).le)]

theorem small_four (hn : 0 < N) : small N ^ 4 = (Real.sqrt N)⁻¹ := by
  rw [show (4:ℕ) = 2*2 from rfl,pow_mul,small_two N,inv_pow,fourthRoot_two hn]

theorem small_eight (hn : 0 < N) : small N ^ 8 = N⁻¹ := by
  rw [show (8:ℕ) = 4*2 from rfl,pow_mul,small_four hn,inv_pow,Real.sq_sqrt hn.le]

theorem small_budget (hn : 1 ≤ N) (hv : 0 ≤ v) :
    let u := small N
    u^7 ≤ 10*u/Real.sqrt N ∧ u^7 ≤ 10*u/Real.sqrt N/fourthRoot N ∧
    3*u^14 ≤ 10*u/N/fourthRoot N ∧
    5*(2*(u^18+u^14*v)) ≤ 10*u/N/N + 10*u/N*v := by
  have h := zero_lt_one.trans_le hn
  have hu := small_le hn
  have hp := (small_pos N).le
  dsimp only
  simp only [div_eq_mul_inv,← small_eight h,← small_four h,← small_two N]
  refine ⟨?_,?_,?_,?_⟩
  · refine (pow_le_pow_of_le_one hp hu (by decide : 5 ≤ 7)).trans ?_
    linarith only [show 0 ≤ small N ^ 5 by positivity]
  · linarith only [show 0 ≤ small N ^ 7 by positivity]
  · linarith only [pow_le_pow_of_le_one hp hu (by decide : 11 ≤ 14),
      show 0 ≤ small N ^ 11 by positivity]
  · linarith only [pow_le_pow_of_le_one hp hu (by decide : 17 ≤ 18),
      mul_le_mul_of_nonneg_right (pow_le_pow_of_le_one hp hu (by decide : 9 ≤ 14)) hv]

end Critical.Shield.Alarm.Mass.Force
