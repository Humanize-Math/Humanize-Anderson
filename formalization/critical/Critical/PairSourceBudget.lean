import Critical.PairSourceSpread

/-! Interpolate a pointwise smallness bound with spatial clustering.
The exponent loss is two powers of the small parameter, including constants. -/
noncomputable section
namespace Critical.Shield.Alarm.Mass.Force.Mean
open Function MeasureTheory PAM4D FixedMass ShortTest Filter Method Seed Set OffBall Modes
open scoped FixedMass ComplexConjugate InnerProductSpace Classical Topology ENNReal
local instance pairSourceBudgetFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
local instance pairSourceBudgetProb : IsProbabilityMeasure (volume : Measure UnitTorus) :=
  ⟨by rw [torusVolume4]; norm_num⟩
set_option maxHeartbeats 540000



variable {n l α : ℕ} {κ K H q x B : ℝ} {C : Ends (Fin n) → ℂ}
local notation "w" => Real.exp x

theorem tighten (h : Spread κ w K C)
    (hq : 0 < q) (hb : ∀ z, ‖C z‖ ≤ B/w^(6*n)) :
    Spread (κ/3073) w (q⁻¹*B+q^3072*K) C := by
  intro z i j
  let y := κ/3073 * (dist (z i) (z j)/w)
  have he : Real.exp y ≤ q⁻¹ + q^3072 * Real.exp (3073*y) := by
    by_cases h : Real.exp y ≤ q⁻¹
    · exact h.trans (le_add_of_nonneg_right (by positivity))
    have hh : 1 ≤ q * Real.exp y := by
      rw [← div_le_iff₀' hq,one_div]
      exact (not_le.mp h).le
    refine le_add_of_nonneg_of_le (by positivity) ?_
    have he : Real.exp (3073*y) = Real.exp y ^ 3072 * Real.exp y := by
      rw [← Real.exp_nat_mul,← Real.exp_add]
      norm_num
      ring_nf
    rw [he,← mul_assoc,← mul_pow]
    exact le_mul_of_one_le_left (Real.exp_pos _).le (one_le_pow₀ hh)
  rw [Real.exp_neg,← div_eq_mul_inv,le_div_iff₀ (Real.exp_pos _)]
  rw [show 3073*y = κ*(dist (z i) (z j)/w) by unfold y; ring] at he
  refine (mul_le_mul_of_nonneg_left he (norm_nonneg (C z))).trans ?_
  rw [mul_add,add_div,mul_comm _ q⁻¹,mul_div_assoc,mul_div_assoc]
  refine add_le_add (mul_le_mul_of_nonneg_left (hb z) (by positivity)) ?_
  rw [mul_left_comm]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  have ha := h z i j
  rw [Real.exp_neg,← div_eq_mul_inv,le_div_iff₀ (Real.exp_pos _)] at ha
  exact ha


theorem weighted_eventually (hK : 0 ≤ K) (hH : 0 ≤ H) (hk : 0 < κ)
    (hn : 2 ≤ n) (hu : n ≤ 4) (ha : α+2 ≤ l) (hl : l ≤ 3072) :
    ∀ᶠ N in atTop, ∀ {x : ℝ} {C : Ends (Fin n) → ℂ},
      Spread κ (Real.exp x) K C →
      (∀ z, ‖C z‖ ≤ H*tiny N^l/(Real.exp x)^(6*n)) →
      ∀ e : Fin n × Bool ≃ Fin ((2*n-1)+1),
        ordinaryCumulantNorm n (Real.exp x) (C ∘ Segment.site e) ≤ tiny N^α := by
  obtain ⟨J,hj⟩ := spatial_cost (by positivity : 0 < κ/3073/16)
  have hJ := hj.bound
  let A := polyFee (κ/3073)
  have hA : 0 ≤ A := by unfold A polyFee; positivity
  filter_upwards [tiny_margins (A*(H+K)*(1+J)^7),eventually_ge_atTop (1:ℝ)] with N hp hn'
  intro x C h hB e
  have ht := tiny_pos (zero_lt_one.trans_le hn')
  have ht' := tiny_small hn'
  have hg := tighten h ht hB
  have he := spread_relative hg (by positivity) (by positivity) hu (by omega) e hj
  have h₀ : (tiny N)⁻¹ * (H*tiny N^l) ≤ H*tiny N^(α+1) := by
    rw [inv_mul_le_iff₀ ht]
    calc
      _ ≤ H*tiny N^((α+1)+1) :=
        mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one ht.le ht' (by omega)) hH
      _ = _ := by rw [pow_succ]; ring
  have h₁ : tiny N^3072*K ≤ K*tiny N^(α+1) := by
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one ht.le ht' (by omega)) hK
  refine he.trans ((mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (add_le_add h₀ h₁) hA) (by positivity)).trans ?_)
  rw [pow_succ]
  linarith only [mul_le_mul_of_nonneg_right hp (pow_nonneg ht.le α),pow_nonneg ht.le α]

end Critical.Shield.Alarm.Mass.Force.Mean
