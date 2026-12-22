import Critical.MeterSensorRadius

/-! Any prescribed exceptional probability exponent is available for
sufficiently small mesh parameter β. -/
noncomputable section
namespace Critical.Shield.Method.Vary.Gauge
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 800000

theorem large_history (Q : ℝ) :
    ∀ᶠ β in 𝓝[>] (0:ℝ), ∀ (q : Plan β) (m : Method q.setup),
      q.δ ≤ β → Q ≤ historyExponent m := by
  let L := switch_exists.choose
  have hL : 0 < L := switch_exists.choose_spec.1
  have ev : ∀ᶠ β in 𝓝[>] (0:ℝ), Q * (10*β) < 2*L*L :=
    (show Continuous (fun β : ℝ => Q*(10*β)) by fun_prop).continuousWithinAt.eventually
      (gt_mem_nhds (by simpa using (show 0 < 2*L*L by positivity)))
  filter_upwards [ev] with β hβ q m hq
  let d := 10*q.setup.δ
  have hδ : 0 < d := mul_pos (by norm_num) q.setup.pos
  have hδ' : d ≤ 1/8 := q.setup.small
  have hp := q.setup.beta
  have hd : d ≤ 10*β := mul_le_mul_of_nonneg_left hq (by norm_num)
  have hh := m.pos
  have h₁ : 1 ≤ 17/d := (le_div_iff₀ hδ).mpr (by linarith only [hδ'])
  have h₂ : 1 ≤ 2*m.H+1+6*d := by linarith only [hh,hδ]
  have h₃ : L/(10*β) ≤ L/m.H+L/d :=
    (div_le_div_of_nonneg_left hL.le hδ hd).trans (le_add_of_nonneg_left (by positivity))
  have hs : 1 ≤ q.setup.loss.K :=
    (le_add_of_nonneg_right (div_nonneg (by norm_num)
      (Real.log_nonneg (le_add_of_nonneg_right q.setup.ratio.le)))).trans q.setup.capacity
  calc
    Q ≤ 2*L*(L/(10*β)) := by
      rw [← mul_div_assoc]
      exact (le_div_iff₀ (by positivity)).mpr hβ.le
    _ ≤ gateRate m L := mul_le_mul_of_nonneg_left
      (h₃.trans (le_mul_of_one_le_right (by positivity) (one_le_mul_of_one_le_of_one_le h₁ h₂)))
      (by positivity)
    _ ≤ amplification m := le_mul_of_one_le_left (gateRate_nonneg m hL.le)
      (by linarith only [q.setup.amp])
    _ ≤ historyExponent m := le_mul_of_one_le_right (amplification_nonneg m) hs

theorem probability_exponents {β Q : ℝ} {q : Plan β} (m : Method q.setup) (K : ℝ)
    (hQ : Q ≤ historyExponent m) :
    Q + 2 ≤ 256*(2*Board.frozenExponent q m.H K) ∧ Q + 2 ≤ crudePrice m + 2 := by
  have hh := historyExponent_nonneg m
  have hf := Board.frozenExponent_history m K
  have hc : 108+2*historyExponent m ≤ crudePrice m := le_max_right _ _
  constructor <;> linarith only [hQ,hh,hf,hc]

end Critical.Shield.Method.Vary.Gauge

