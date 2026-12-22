import Critical.TransitSeedTimes

/-! The intermediate observation can be taken much later than the
fixed comparison at a*N. The underlying cutoff, grid and law do not change. -/
noncomputable section
namespace Critical.Seed.View
open PAM4D FixedMass MeasureTheory Modes Readout Filter Set Critical.Budget
open scoped FixedMass
local instance transitMidLengthInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 320000

variable {β N Z : ℝ} {q : Plan β}

def midway (β N : ℝ) : ℝ := (100000000*β)*N

theorem midway_pos (h : 0 < β) (hn : 0 < N) : 0 < midway β N := by
  unfold midway
  positivity

theorem midway_low (hb : β ≤ 1/100000000) (hn : 0 < N) : midway β N ≤ N :=
  mul_le_of_le_one_left hn.le (by linarith only [hb])

theorem midway_rate (h : 0 < N) : rate N (midway β N) = 100*β := by
  unfold rate midway tau a
  field_simp
  ring

structure Middle (q : Plan β) (N Z : ℝ) : Prop where
  pos : 0 < Z
  low : Z ≤ N
  log : Real.log 10 ≤ 4*(rate N Z*N)
  rate_low : 10*β + rate N Z/2 ≤ rate N Z
  short : 2*β*N ≤ a*Z
  scale : 250000*β*N ≤ a*Z
  small : q.setup.loss.amount (Real.exp (-5*(rate N Z*N))) (250000*β) N
      (cap q * Real.exp (4*(2*β)*N)) ≤
    D q * Real.exp (-7*(rate N Z*N)/2)

theorem middle (q : Plan β) (hb : β ≤ 1/100000000) :
    ∀ᶠ N in atTop, Middle q N (midway β N) := by
  have hp := q.beta
  have he : 2*(5*(100*β))+4*(2*β)+7*(100*β)/2 < (250000*β)/10 := by
    linarith only [hp]
  have ht := q.setup.loss.eventual_amount (C := cap q) he (by linarith only [hb])
  filter_upwards [ht,eventually_gt_atTop (0:ℝ),eventually_ge_atTop (Real.log 10 / (4*(100*β)))]
    with N hh hn hlog
  refine ⟨midway_pos hp hn,midway_low hb hn,?_,?_,?_,?_,?_⟩
  · rw [midway_rate hn,← mul_assoc]
    exact (div_le_iff₀ (by positivity : 0 < 4*(100*β))).mp hlog |>.trans_eq (mul_comm _ _)
  · rw [midway_rate hn]
    linarith only [hp]
  · unfold midway a
    linarith only [mul_pos hp hn]
  · unfold midway a
    linarith only [mul_pos hp hn]
  rw [midway_rate hn,show -5*(100*β*N) = -(5*(100*β))*N by ring]
  refine hh.trans ((Real.exp_le_exp.mpr ?_).trans
    (le_mul_of_one_le_left (Real.exp_pos _).le (one q)))
  linarith only [mul_pos hp hn]

namespace Middle
variable (h : Middle q N Z)
include h
theorem positive : 0 < N := h.pos.trans_le h.low

theorem rate_pos : 0 < rate N Z := by
  have := h.positive
  have := h.pos
  unfold rate tau a
  positivity

theorem rate_bound : rate N Z ≤ tau a := by
  unfold rate
  rw [div_le_iff₀ h.positive]
  exact mul_le_mul_of_nonneg_left h.low (by norm_num [tau,a])

theorem damp : Real.exp (-5*(rate N Z*N)) ≤ 1 ∧
    (Real.exp (-5*(rate N Z*N)))⁻¹^2 ≤ Real.exp (4*N) := by
  rw [rate_eq h.positive,← Real.exp_neg,sq,← Real.exp_add,Real.exp_le_one_iff,Real.exp_le_exp]
  unfold tau a
  constructor <;> linarith only [h.pos,h.low]

theorem interval : -N ≤ -a*Z ∧ -a*Z ≤ -(2*β)*N ∧ -(2*β)*N ≤ -β*N := by
  refine ⟨?_,by linarith only [h.short],by linarith only [mul_pos q.beta h.positive]⟩
  unfold a
  linarith only [h.pos,h.low]

end Middle
end Critical.Seed.View
