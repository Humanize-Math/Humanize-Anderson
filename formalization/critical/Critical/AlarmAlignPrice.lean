import Critical.AlarmAlignBase

/-! Any uniform bound on the unscaled difference of physical
readouts is negligible compared with the microscopic variance at
the last face. -/
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance alarmAlignPriceInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 670000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {β N K B J : ℝ} {q : Plan β} {m : Method q.setup}
  {D : Set ℝ}
local notation "State" => Trajectory.Body

open MeanPath
namespace Gauge
variable (s : Gauge W φ m B N) {M : ℝ} {x : State} {j : ℕ} {u : ℝ}



theorem absorb {R : ℝ} (hβ : 0 < β) (hR : 0 < R) (A : ℝ) :
    ∀ᶠ N in atTop, ∀ {i : Cutoff}, Record.Corridor N i →
      ∀ a : ℝ, |a| ≤ A → Real.exp (-β*N)^2 * |a| ≤ R/4*i.variance := by
  have he := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (1:ℝ)
    (2*β) (by positivity)).const_mul A
  rw [mul_zero] at he
  filter_upwards [he.eventually (ge_mem_nhds (show (0:ℝ) < R/4 by positivity))]
    with N hn
  intro i hi a ha
  have hp := i.length_pos.trans_eq hi.length
  have h₁ : Real.exp (-β*N)^2 * A ≤ R/4*N⁻¹ := by
    rw [← div_eq_mul_inv,le_div_iff₀ hp,sq,← Real.exp_add]
    rw [show -β*N + -β*N = -(2*β)*N by ring]
    simp only [Real.rpow_one] at hn
    linarith only [hn]
  exact (mul_le_mul_of_nonneg_left ha (sq_nonneg _)).trans (h₁.trans
    (mul_le_mul_of_nonneg_left (inv_le_pair hi) (by positivity)))

end Gauge
end Critical.Shield.Method.Vary

