import Critical.TransitBalance
import Critical.FastThetaScale
import Critical.LoopDet

noncomputable section
namespace Critical.Shield.Alarm.Mass
open Filter MeasureTheory PAM4D FixedMass Finset Modes Set LinearFlow.Meter.Trace
open scoped FixedMass Topology
local instance transitBalanceTraceInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 670000

variable {η t x : ℝ} {a : RealAxis.HeatSymbol} {G : KineticMatrix}


theorem projected_loop (he : 0 ≤ η) (hu : η ≤ 1/32) (hG : matrixCube G η) :
    |loop (coefficient G) - continuum| ≤ 9 * η ∧ |loop (coefficient G)| ≤ 1 := by
  have hh := TwoLoop.Return.det_control he hu hG
  have hl : 1/2 ≤ Real.sqrt G.det := by linarith only [hu,(abs_le.mp hh).1]
  have hp := Real.two_le_pi
  have hc : 1 ≤ 8*coefficient G := by
    unfold coefficient
    linarith only [mul_le_mul (by nlinarith only [hp] : (4:ℝ) ≤ Real.pi^2)
      hl (by positivity) (by positivity)]
  have hw := zero_lt_one.trans_le hc
  have hs : |loop (coefficient G)| ≤ 1 := by
    rw [loop,abs_of_pos (one_div_pos.mpr hw)]
    exact (div_le_one hw).mpr hc
  have h₀ : continuum = loop (coefficient G) * Real.sqrt G.det := by
    have := Real.pi_pos
    have : 0 < Real.sqrt G.det := by linarith only [hl]
    unfold continuum loop coefficient
    field_simp
    ring
  refine ⟨?_,hs⟩
  rw [h₀,← mul_one_sub,abs_mul,abs_sub_comm]
  exact (mul_le_of_le_one_left (abs_nonneg _) hs).trans hh

def traceFee := 2*traceCost + 72*continuum + 9

theorem traceFee_pos : 0 < traceFee := by
  unfold traceFee
  have := continuum_pos
  have := traceCost_positive
  positivity

theorem measured_trace (he : 0 ≤ η) (hu : η ≤ 1/32) (hG : matrixCube G η)
    (ha : a.ω = matrixSymbol G) (ht : 0 < t) (hv : t ≤ η) :
    |normalized a t - continuum| ≤ (2*traceCost+72*continuum)*η := by
  have hd : 0 ≤ 4*η := by positivity
  have h' : 4*η ≤ 1/2 := by linarith only [hu]
  have ht' : t ≤ 1/4 := by linarith only [hv,hu]
  have hc := traceCost_positive
  have hh := continuum_pos
  have hs := trace_sandwich ht hd (by linarith only [h']) a
    (by
      intro k
      rw [ha]
      exact (hG.bound he k).trans
        (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left zero_le_one) hd))
  have hl := scale_rate ht ht' (by rwa [abs_of_nonneg hd] : |4*η| ≤ 1/2)
  have hr := scale_rate ht ht' (by rwa [abs_neg,abs_of_nonneg hd] : |-(4*η)| ≤ 1/2)
  rw [← sub_eq_add_neg] at hr
  have h₁ := mul_le_mul_of_nonneg_left (show (4*η)^2 ≤ 4*η by rw [sq]; exact mul_le_of_le_one_left hd (h'.trans (by norm_num))) hh.le
  have h₂ := mul_le_mul_of_nonneg_left hv hc.le
  rw [abs_le]
  constructor <;> linarith only [h₁,h₂,hs.1,hs.2,(abs_le.mp hl).1,(abs_le.mp hr).2]

theorem matched_trace (he : 0 ≤ η) (hu : η ≤ 1/32) (hG : matrixCube G η)
    (ha : a.ω = matrixSymbol G) (ht : 0 < t) (hv : t ≤ η) :
    |normalized a t - loop (coefficient G)| ≤ traceFee * η := by
  refine (abs_sub_le _ continuum _).trans ?_
  rw [abs_sub_comm continuum]
  exact (add_le_add (measured_trace he hu hG ha ht hv)
    (projected_loop he hu hG).1).trans_eq (by unfold traceFee; ring)

end Critical.Shield.Alarm.Mass

