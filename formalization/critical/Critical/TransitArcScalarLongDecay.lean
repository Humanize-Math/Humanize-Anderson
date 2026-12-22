import Critical.TangentFlowSpaceDecay
import Critical.TransitArcScalarCable


noncomputable section
namespace Critical.Tangent.Cubic
open PAM4D FixedMass MeasureTheory Modes Filter Topology
open scoped FixedMass InnerProductSpace ComplexConjugate
local instance arcLongDecayFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 650000
local notation "I" => PAM4D.Grid 4
variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}
variable {t : ℝ} {a : RealAxis.HeatSymbol}

open Shield.Alarm.Mass (radiusTime multiplier multiplier_pos pos)

namespace Warm
set_option synthInstance.maxSize 1024
open ProbabilityTheory
open scoped NNReal
local notation "χ" => compactTorusCharacter 1

local notation "ν" => Measure.prod (volume : Measure UnitTorus) (volume : Measure UnitTorus)
variable {s : ℝ} {Q : Measure UnitTorus}
local instance arcLongDecayProb : IsProbabilityMeasure (volume : Measure UnitTorus) :=
  ⟨by rw [torusVolume4]; norm_num⟩
variable {r d b C A B g H : ℝ} {n : ℕ} {u : ℂ}
open scoped ENNReal

variable {N c α R : ℝ}

def longShare (s r R : ℝ) :=
  (Real.exp (-(2/r*(400*R/Real.sqrt s))) + s^22) / wireCost

theorem longShare_pos (s r R : ℝ) : 0 < longShare s r R :=
  div_pos (by positivity) (zero_lt_one.trans_le wireCost_large)

theorem longShare_le (hs : 0 < s) (hu : s ≤ 1) (r R : ℝ) :
    longShare s r R ≤ share s r R :=
  div_le_div_of_nonneg_right (add_le_add le_rfl
    (pow_le_pow_of_le_one hs.le hu (by decide : 20 ≤ 22))) (zero_le_one.trans wireCost_large)

/-- The exponentially small probability term is allowed to be independent of
    the separation radius, even at the microscopic end of the grid. -/
theorem long_budget_loss (hc : 0 < c) (hd : 0 ≤ d) :
    ∀ᶠ N in atTop, ∀ {s R : ℝ}, 0 < s → Real.exp (-(12*N)) ≤ s →
      reach N*Real.sqrt s/400 ≤ R → loss N c d s R ≤ longShare s (reach N) R / 4 := by
  let L := Real.log (4*wireCost)
  have he := (isLittleO_log_rpow_atTop
    (by norm_num : (0:ℝ) < 1/40000000)).tendsto_div_nhds_zero.eventually
      (ge_mem_nhds (show (0:ℝ) < c/(1600*(d+1)) by positivity))
  filter_upwards [reach_large.eventually (eventually_ge_atTop (1600*(L+2)/c)),he,
    eventually_ge_atTop (1:ℝ),eventually_ge_atTop L] with N hn hl hp hv s R hs hr hR
  have hn' := zero_lt_one.trans_le hp
  have hx : 0 < reach N := Real.rpow_pos_of_pos hn' _
  have hw : 0 < 4*wireCost := mul_pos (by norm_num) (zero_lt_one.trans_le wireCost_large)
  have hk : 1600*(L+2) ≤ reach N*c := (div_le_iff₀ hc).mp hn
  have hl' : 1600*(d+1)*Real.log N ≤ c*reach N := by
    have := (div_le_div_iff₀ hx (by positivity)).mp hl
    rwa [mul_comm (1600*(d+1))]
  have hu : reach N/400 ≤ R/Real.sqrt s := by
    rw [le_div_iff₀ (by positivity)]
    exact (le_of_eq (by ring : reach N/400 * Real.sqrt s = reach N * Real.sqrt s/400)).trans hR
  have ht := Real.log_nonneg hp
  have ho : L + d * Real.log N + 2 ≤ c * reach N / 400 := by
    linarith only [hk,hl',ht,mul_pos hc hx]
  have hL : 0 ≤ L := Real.log_nonneg (by linarith only [wireCost_large])
  have ha : 0 ≤ c-800/reach N := by
    rw [sub_nonneg,div_le_iff₀ hx]
    linarith only [ho,hL,mul_nonneg hd ht]
  have h₁ : 4*wireCost*(N^d*Real.exp (-(c*(R/Real.sqrt s)))) ≤
      Real.exp (-(2/reach N*(400*R/Real.sqrt s))) := by
    rw [← Real.exp_log hw,Real.rpow_def_of_pos hn',← Real.exp_add,← Real.exp_add,
      Real.exp_le_exp]
    have hb := mul_le_mul_of_nonneg_left hu ha
    rw [sub_mul,sub_mul,show 800/reach N*(reach N/400) = 2 by field_simp;ring,
      show 800/reach N*(R/Real.sqrt s) = 2/reach N*(400*R/Real.sqrt s) by ring] at hb
    unfold L at ho
    linarith only [ho,hb]
  have h₂ : 4*wireCost*Real.exp (-(300*N)) ≤ s^22 := by
    refine le_trans ?_ (pow_le_pow_left₀ (Real.exp_pos _).le hr 22)
    rw [← Real.exp_log hw,← Real.exp_add,← Real.exp_nat_mul,Real.exp_le_exp]
    norm_num
    unfold L at hv
    linarith only [hp,hv]
  rw [loss,longShare,le_div_iff₀ (by norm_num),
    le_div_iff₀ (zero_lt_one.trans_le wireCost_large)]
  linarith only [h₁,h₂]
end Warm

end Critical.Tangent.Cubic
