import PaperAlignment.PrefixLogEntry

/-! Explicit powers of the logarithm for the three initial tensors
and the source of the third cumulant. -/
noncomputable section
namespace Critical.Shield.Alarm.Mass.Force.Mean.LogBound
open Function MeasureTheory PAM4D FixedMass ShortTest Filter Method Seed Set OffBall Modes
open scoped FixedMass ComplexConjugate InnerProductSpace Classical Topology ENNReal
local instance logMassWeightFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
local instance logMassWeightProb : IsProbabilityMeasure (volume : Measure UnitTorus) :=
  ⟨by rw [torusVolume4]; norm_num⟩
set_option maxHeartbeats 980000



variable {n l α : ℕ} {κ K H q x B : ℝ} {C : Ends (Fin n) → ℂ}
local notation "w" => Real.exp x

variable {N D : ℝ}

def budget (N : ℝ) (k : ℕ) := scale N^64 * tiny N^k

theorem budget_pos (hn : 1 ≤ N) (k : ℕ) : 0 < budget N k := by
  have hp := zero_lt_one.trans_le (scale_one hn)
  have ht := tiny_pos (zero_lt_one.trans_le hn)
  unfold budget
  positivity

theorem bare (hn : 1 ≤ N) (k : ℕ) : tiny N^k ≤ budget N k :=
  le_mul_of_one_le_left (pow_nonneg (tiny_pos (zero_lt_one.trans_le hn)).le _)
    (one_le_pow₀ (scale_one hn))

theorem inv_first (hn : 1 ≤ N) : N⁻¹ ≤ budget N 512 := by
  rw [← tiny_512 (zero_lt_one.trans_le hn)]
  exact bare hn _

theorem inv_second (hp : 0 < N) : budget N 1024 = N⁻¹ * budget N 512 := by
  rw [budget,budget,show 1024 = 512+512 from rfl,pow_add,tiny_512 hp,mul_left_comm]

theorem weighted_log (hK : 0 ≤ K) (hH : 0 ≤ H) (hk : 0 < κ)
    (hn : 0 < n) (hu : n ≤ 4) (ha : α ≤ 20) (hl : l ≤ 2048) :
    ∀ᶠ N in atTop, ∀ {x : ℝ} {C : Ends (Fin n) → ℂ},
      Spread κ (Real.exp x) K C →
      Height x (H*(scale N^α*tiny N^l)) C →
      ∀ e : Fin n × Bool ≃ Fin ((2*n-1)+1),
        ordinaryCumulantNorm n (Real.exp x) (C ∘ Segment.site e) ≤ budget N l := by
  obtain ⟨T,hT,ht⟩ := weighted hk hK
  filter_upwards [above (T*(H+1)),eventually_ge_atTop (1:ℝ)] with N h hn'
  intro x C hs hb e
  have hd := scale_one hn'
  have hg := zero_lt_one.trans_le hd
  have hp := zero_lt_one.trans_le hn'
  have ht' := tiny_pos hp
  have h₀ : (N⁻¹)^4 ≤ scale N^20*tiny N^l := by
    rw [← tiny_512 hp,← pow_mul]
    exact (pow_le_pow_of_le_one ht'.le (tiny_small hn') hl).trans
      (le_mul_of_one_le_left (by positivity) (one_le_pow₀ hd))
  have h₁ := mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hd ha)
    (by positivity : 0 ≤ tiny N^l)
  refine (ht hn' (by positivity : 0 ≤ H*(scale N^α*tiny N^l)) hn hu hs hb e).trans ?_
  refine (mul_le_mul_of_nonneg_left (add_le_add (mul_le_mul_of_nonneg_left h₁ hH) h₀)
    (show 0 ≤ T*scale N^43 by positivity)).trans ?_
  calc
    _ = T*(H+1)*(scale N^63*tiny N^l) := by ring
    _ ≤ scale N*(scale N^63*tiny N^l) := by gcongr
    _ = budget N l := by unfold budget; ring

theorem weighted_bare (hK : 0 ≤ K) (hH : 0 ≤ H) (hk : 0 < κ)
    (hn : 0 < n) (hu : n ≤ 4) (hl : l ≤ 2048) :
    ∀ᶠ N in atTop, ∀ {x : ℝ} {C : Ends (Fin n) → ℂ},
      Spread κ (Real.exp x) K C →
      Height x (H*tiny N^l) C →
      ∀ e : Fin n × Bool ≃ Fin ((2*n-1)+1),
        ordinaryCumulantNorm n (Real.exp x) (C ∘ Segment.site e) ≤ budget N l := by
  simpa only [pow_zero,one_mul] using weighted_log hK hH hk hn hu (Nat.zero_le _) hl

end Critical.Shield.Alarm.Mass.Force.Mean.LogBound
