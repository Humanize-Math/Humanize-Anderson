import Critical.TransitArcTurnCross
import Critical.TransitArcTurnSide

noncomputable section
namespace Critical.Tangent.Cubic.Warm
open MeasureTheory Even Filter Topology
variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {s b A σ N : ℝ} {X Y : Tap → Slot Ω}

set_option maxHeartbeats 365000

theorem crossing_window (hb : 0 < b) :
    ∀ᶠ A in atTop, ∀ {N : ℝ}, 1 ≤ N → N ≤ A → 162*Real.exp (-b*A) ≤ (1/N^10)^4 := by
  have ht := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero ((40:ℕ):ℝ) b hb).const_mul 162
  rw [mul_zero] at ht
  have he : ∀ᶠ a : ℝ in atTop, 162*(a^(40:ℕ)*Real.exp (-b*a)) ≤ 1 := by
    simpa only [Real.rpow_natCast,neg_mul] using
      (ht.eventually (ge_mem_nhds (by norm_num : (0:ℝ) < 1)))
  filter_upwards [he] with A hh N hn ha
  have hp := zero_lt_one.trans_le hn
  rw [div_pow,one_pow,← pow_mul,le_div_iff₀ (by positivity)]
  have he' := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hp.le ha 40) (Real.exp_pos (-b*A)).le
  change 162*Real.exp (-b*A)*N^40 ≤ 1
  linarith only [hh,he']

theorem crossing_estimates (hp : 0 ≤ b*A) (hs : 0 < s) (hσ : 0 ≤ σ)
    (ht : 162*Real.exp (-b*A) ≤ (1/N^10)^4) :
    4*stepBound s b A*levelBound s b A ≤ 1/s^6*(1/N^10)^4 ∧
    8*stepBound s b A*levelBound s b A*σ ≤ σ/s^6*(1/N^10)^4 ∧
    54*stepBound s b A*levelBound s b A^2*σ ≤ σ/s^9*(1/N^10)^4 := by
  have h₀ : Real.exp (-(3*b)*A) * Real.exp (b*A) ≤ Real.exp (-b*A) := by
    rw [← Real.exp_add,Real.exp_le_exp]
    linarith only [hp]
  have h₁ : Real.exp (-(3*b)*A) * Real.exp (b*A)^2 = Real.exp (-b*A) := by
    rw [sq,← Real.exp_add,← Real.exp_add]
    ring_nf
  have h₂ : 24*(Real.exp (-(3*b)*A) * Real.exp (b*A)) ≤ (1/N^10)^4 :=
    by linarith only [ht,h₀,Real.exp_pos (-b*A)]
  have h₃ : 12*(Real.exp (-(3*b)*A) * Real.exp (b*A)) ≤ (1/N^10)^4 :=
    by linarith only [ht,h₀,Real.exp_pos (-b*A)]
  unfold stepBound levelBound
  refine ⟨le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left h₃ (by positivity)),
    le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left h₂ (by positivity)),
    le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left ht (by positivity))⟩
  · ring
  · ring
  rw [← h₁]
  ring

theorem crossing_small (hp : 0 ≤ b*A) (hs : 0 < s) (hσ : 0 ≤ σ)
    (ht : 162*Real.exp (-b*A) ≤ (1/N^10)^4)
    (h : ∀ p : Ends, Crossing μ (X (sample p)) (Y (sample p)) (levelBound s b A) (stepBound s b A) σ) :
    SmallChange μ X Y s N σ := by
  obtain ⟨h₁,h₂,h₃⟩ := crossing_estimates hp hs hσ ht
  exact ⟨fun p q => ((h p).raw (h q)).trans h₁,
    fun p q => ((h p).two (h q)).trans h₂,fun p q z => ((h p).three (h q) (h z)).trans h₃⟩

end Critical.Tangent.Cubic.Warm
