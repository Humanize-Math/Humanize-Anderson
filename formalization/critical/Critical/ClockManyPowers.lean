import Critical.ClockManyIntegral

/-! Dynamic estimates for the fifth and sixth cumulants. -/
noncomputable section
namespace Critical.Shield.Alarm.Mass.Force
open Function MeasureTheory PAM4D FixedMass ShortTest Filter Set
open scoped FixedMass ComplexConjugate InnerProductSpace Classical Topology ENNReal
local instance manyPowersFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 690000

variable {Z : Type} [MeasurableSpace Z] {μ : Measure Z} [IsProbabilityMeasure μ]
  {V D : Z → UnitTorusOperator} {x H K A B κ γ N : ℝ} {n : ℕ}

theorem prices_six (hK : 0 ≤ K) (hH : 0 ≤ H) (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hk : 0 < κ) (hg : 0 < γ) (hn : 3 ≤ n) (hu : n ≤ 6) :
    ∀ᶠ N in atTop, Prices n N H B K A κ γ := by
  have hp : quota n + 1 + 5 ≤ 255*(n+1) := by unfold quota; omega
  have hq : 255*(n+1) ≤ 3072 := by omega
  have hr : quota n + 1 + 512 + 5 ≤ 3072 := by unfold quota; omega
  have hn' : 0 < n := by omega
  have hl : 2 ≤ n := by omega
  filter_upwards [eventually_ge_atTop (1:ℝ),Spread.weighted_six hK hH hk hl hu hp hq,
    Spread.weighted_six hA (mul_nonneg (cumulantWeightSum_nonneg (Fin n)) hB) hg hl hu hp hq,
    Spread.weighted_six (add_nonneg hK hK) (replaceCost_nonneg n zero_le_one zero_le_one)
      hk hl hu hr le_rfl] with N hN h₁ h₂ h₃
  constructor
  · intro Z _ μ _ V x h s
    exact h₁ h s
  · intro Z _ μ _ V D x h d s i
    exact h₂ (s i) (h.main d hn' i)
  · intro Z _ μ _ V D x s s' h d j
    exact h₃ (s'.diff s) (h.jump d hn' hN j)

theorem quota_six (hn : 0 < N) (hn' : n ≤ 6)
    (hu : (7+B)*tiny N ≤ 1/2) {k : ℕ} (hk : k ≤ B*N) :
    tiny N^(quota n+1) + (n:ℝ)*tiny N^(quota n+1) + (k:ℝ)*tiny N^(quota n+1+512) ≤
      budget N * small N^(4*n+3) := by
  have hp := tiny_pos hn
  have hm : (n:ℝ) ≤ 6 := by exact_mod_cast hn'
  rw [quota_eq hn,pow_add _ _ 512,tiny_512 hn,pow_succ]
  have hk' : (k:ℝ)*N⁻¹ ≤ B := by rw [← div_eq_mul_inv,div_le_iff₀ hn]; exact hk
  have hf : 1+(n:ℝ)+(k:ℝ)*N⁻¹ ≤ 7+B := by linarith
  have he := mul_le_mul_of_nonneg_right ((mul_le_mul_of_nonneg_right hf hp.le).trans hu)
    (pow_nonneg hp.le (quota n))
  linarith only [he]


end Critical.Shield.Alarm.Mass.Force


