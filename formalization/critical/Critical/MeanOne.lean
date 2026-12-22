import Critical.MeanStrict

/-! First-order heat weight. Its homogeneous exponent is negative,
so the natural normalization multiplies the mass by the heat time. -/
noncomputable section
namespace Critical.Shield.Alarm.Mass.Force
open Function MeasureTheory PAM4D FixedMass ShortTest Filter Set
open scoped FixedMass ComplexConjugate InnerProductSpace Classical Topology
local instance meanOneFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 670000

variable {N κ K H B q x : ℝ} {n α l : ℕ}


theorem Spread.weighted_one (hK : 0 ≤ K) (hH : 0 ≤ H) (hk : 0 < κ)
    (ha : α+5 ≤ l) (hl : l ≤ 3072) :
    ∀ᶠ N in atTop, ∀ {x : ℝ} {C : Ends (Fin 1) → ℂ},
      Spread κ (Real.exp x) K C →
      (∀ z, ‖C z‖ ≤ H*tiny N^l/(Real.exp x)^(6*1)) →
      radiusTime x * (∫ z, ‖C z‖) ≤ tiny N^α := by
  obtain ⟨J,hj⟩ := spatial_cost (by positivity : 0 < κ/769/64/16)
  have hJ := hj.bound
  filter_upwards [tiny_margins ((H+K)*(1+J)^7),eventually_ge_atTop (1:ℝ)] with N hp hn'
  intro x C h hB
  have ht := tiny_pos (zero_lt_one.trans_le hn')
  have ht' := tiny_small hn'
  have hg := h.refine_bound (by positivity : 0 < tiny N^4) hB
  have he := hg.integrate (by positivity) (by positivity) (by decide) (by decide) hj
  rw [← pow_mul] at he
  have h₀ : (tiny N^4)⁻¹ * (H*tiny N^l) ≤ H*tiny N^(α+1) := by
    rw [inv_mul_le_iff₀ (by positivity)]
    calc
      _ ≤ H*tiny N^((α+1)+4) :=
        mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one ht.le ht' (by omega)) hH
      _ = _ := by rw [pow_add]; ring
  have h₁ : tiny N^(4*768)*K ≤ K*tiny N^(α+1) := by
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one ht.le ht' (by omega)) hK
  have hb : (∫ z, ‖C z‖) * Real.exp x ^ 4 / Real.exp x ^ (2*1) ≤ tiny N^α := by
    refine he.trans ((mul_le_mul_of_nonneg_right (add_le_add h₀ h₁) (by positivity)).trans ?_)
    rw [pow_succ]
    linarith only [mul_le_mul_of_nonneg_right hp (pow_nonneg ht.le α),pow_nonneg ht.le α]
  rw [show (Real.exp x)^4 = (Real.exp x)^2 * (Real.exp x)^2 from pow_add (Real.exp x) 2 2,← mul_assoc,show 2*1 = 2 from rfl,
    mul_div_cancel_right₀ _ (pow_ne_zero _ (Real.exp_pos _).ne'),mul_comm] at hb
  exact hb

end Critical.Shield.Alarm.Mass.Force
