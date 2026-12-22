import Critical.ContactWeightedMean
import Critical.ContactSmooth

/-! Payment of the two mean estimates. A sixteenth of a power is
available to absorb the constants and logarithmic losses. -/
noncomputable section
namespace Critical.Trajectory.FirstContact.Contact
open PAM4D FixedMass MeasureTheory Modes Readout Stay Filter Topology
open scoped FixedMass
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 370000

variable {Ω : Type*} [MeasurableSpace Ω] {δ : ℝ} {y : Contact Ω δ}
  {Q : ProbabilityMeasure Ω} {b : Source Q y.d y.S}

theorem mean_charges :
    ∀ᶠ g : ℝ in 𝓝[>] 0, ∀ K : ℝ, 1 ≤ K →
      g^(15/8:ℝ) ≤ K/4*g^(29/16:ℝ) ∧ 4*g^(15/8:ℝ) ≤ g := by
  have hp : Tendsto (fun g : ℝ => g^(1/16:ℝ)) (𝓝[>] 0) (𝓝 0) := by
    have hc : Continuous (fun g : ℝ => g^(1/16:ℝ)) :=
      continuous_id.rpow_const (fun _ => Or.inr (by norm_num))
    simpa only [ContinuousWithinAt, Real.zero_rpow (by norm_num : (1/16:ℝ) ≠ 0)] using hc.continuousWithinAt
      (s := Set.Ioi 0) (x := 0)
  filter_upwards [hp.eventually (ge_mem_nhds (by norm_num : (0:ℝ) < 1/4)),
    self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (ge_mem_nhds zero_lt_one)] with g h hg ht
  intro K hk
  change 0 < g at hg
  change g^(1/16:ℝ) ≤ 1/4 at h
  rw [show (15/8:ℝ) = 1/16 + 29/16 by norm_num,Real.rpow_add hg]
  constructor
  · exact mul_le_mul_of_nonneg_right (h.trans (by linarith)) (by positivity)
  · rw [← mul_assoc]
    exact (mul_le_of_le_one_left (by positivity) (show 4*g^(1/16:ℝ) ≤ 1 by linarith)).trans
      ((Real.rpow_le_rpow_of_exponent_ge hg ht (by norm_num : (1:ℝ) ≤ 29/16)).trans_eq (Real.rpow_one g))

theorem mean_checks {g K : ℝ}
    (h : g^(15/8:ℝ) ≤ K/4*g^(29/16:ℝ) ∧ 4*g^(15/8:ℝ) ≤ g)
    (hp : Source.meanPrice (y.expected Q b) y.S ≤ g^(15/8:ℝ)) :
    y.MeanChecks Q b g K := by
  obtain ⟨hm,hd⟩ := Source.cell_prices (y.expected_continuous Q b) y.positive
  refine ⟨hm.trans (hp.trans h.1), hd.trans ?_⟩
  rw [mul_comm (4:ℝ),mul_assoc]
  exact mul_le_mul_of_nonneg_left ((mul_le_mul_of_nonneg_left hp (by norm_num : (0:ℝ) ≤ 4)).trans h.2)
    y.positive.le

end Critical.Trajectory.FirstContact.Contact
