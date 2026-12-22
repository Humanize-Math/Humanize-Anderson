import PaperAlignment.AnchorDecay

/-! The volume exponent for four entries is 28. The weight contributes
eight further powers and the exponential floor costs at most r⁻³⁶. -/
noncomputable section
namespace Critical.Tangent.Anchored
open PAM4D FixedMass MeasureTheory Function
open scoped FixedMass BigOperators InnerProductSpace
local instance anchCostFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option Elab.async false
set_option maxHeartbeats 420000

open scoped ENNReal
variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
  [IsProbabilityMeasure P] {n : ℕ} {r γ B C ε g H : ℝ}

def Moment (P : Measure Ω) (n : ℕ) (X : Kernel Ω) (b : ℝ) :=
  ∀ p, AEStronglyMeasurable (X p) P ∧
    eLpNorm (X p) ((n+1:ℕ):ℝ≥0∞) P ≤ ENNReal.ofReal b

def loss (n : ℕ) (B : ℝ) := ((n+1:ℕ):ℝ) * gapPrice n B

theorem marked_cost (n : ℕ) (hγ : 0 < γ) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ {r L B C ε g H : ℝ}, 0 < r → r ≤ 1 → 0 ≤ L →
      0 ≤ B → B ≤ C → 0 ≤ ε → 0 ≤ g → 0 ≤ H →
      ∀ V T : Kernel Ω, Continuous (variation (n:=n) P V T) →
      Moment P n (expanded r V) g → Moment P n (expanded r T) H →
      (∀ (z : Relative (n+1)) i, Supported P z (insertion r V T z i) B C γ ε r) →
      expense (n+1) r (variation P V T) ≤
        nearPrice (n+1) L * slotPrice n g H +
        K * (loss n B * C) * Real.exp (-(γ/gapFactor n * L/4)) +
        floorPrice (n+1) r (loss n B * ε) := by
  obtain ⟨K,hK,h⟩ := cutoff_bound (div_pos hγ (gapFactor_pos n)) (n+1) (Nat.succ_pos _)
  refine ⟨K,hK,fun {r L B C ε g H} hr hu hL hB hC hε hg hH V T hf hv ht hs => ?_⟩
  have h₀ : 0 ≤ loss n B := mul_nonneg (Nat.cast_nonneg _) (gapPrice_nonneg hB)
  refine h hr hu hL (slotPrice_nonneg hg hH) (mul_nonneg h₀ (hB.trans hC))
    (mul_nonneg h₀ hε) _ hf ?_ ?_
  · intro z
    rw [dimensionless,← variation_eq]
    exact marked_bound _ _ hg hH hv ht z
  · intro z
    refine (marked_decay V T z hB hC hε (hs z)).trans_eq ?_
    rw [localError,mul_add,← mul_assoc]
    rfl

theorem fourth_exponents (L r ε : ℝ) :
    nearPrice 4 L = 16^7 * L^28 * (1+2*L)^8 ∧
    floorPrice 4 r ε = 2^8*ε/r^36 := ⟨rfl,rfl⟩

end Critical.Tangent.Anchored
end
