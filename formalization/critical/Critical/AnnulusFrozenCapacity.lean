import Critical.AnnulusFrozenCompare

noncomputable section
namespace Critical.Shield.Frozen
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter Set RealAxis
open scoped FixedMass InnerProductSpace ContinuousMap
local instance annulusFrozenCapacityInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 270000

variable {Z : Type} [MeasurableSpace Z] {t w δ D ε : ℝ} {a b : HeatSymbol}

/-- The extra seven percent only affects the tests ruling out a missed
Rayleigh quotient. The decision threshold remains unchanged. -/
theorem capacity_quarter {β : ℝ} (hp : 0 < β) (hb : β ≤ 1/100000000) :
    ∃ K : ℝ, 1 ≤ K ∧ 1 < (β/2/2/6)^(1/4:ℝ)*K ∧ K*(8*(10*β)*(2*112+1)) < 1 := by
  let z := (β/2/2/6)^(1/4:ℝ)
  have hz : 0 < z := by unfold z; positivity
  have he : z ^ 4 = β/2/2/6 := by
    unfold z
    rw [← Real.rpow_mul_natCast (by positivity : 0 ≤ β/2/2/6)]
    norm_num
  have hu : z ≤ 1/100 := by
    apply (pow_le_pow_iff_left₀ hz.le (by norm_num : (0:ℝ) ≤ 1/100)
      (by decide : (4:ℕ) ≠ 0)).mp
    rw [he]
    linarith
  refine ⟨2/z,(le_div_iff₀ hz).mpr (by linarith),?_,?_⟩
  · change 1 < z * (2/z)
    rw [mul_div_cancel₀ _ hz.ne']
    norm_num
  · rw [div_mul_eq_mul_div,div_lt_iff₀ hz]
    have hl := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hz.le hu 3) hz.le
    rw [← pow_succ,he] at hl
    linarith




theorem capacity {β : ℝ} (hp : 0 < β) (hb : β ≤ 1/100000000) :
    ∃ K : ℝ, 1 ≤ K ∧ K*(8*(10*β)*(2*112+1)) < 1 ∧
      ∀ η ∈ Set.Icc (β/2/2) β, 1 < (η/6)^(1/4:ℝ)*K := by
  obtain ⟨K,hK,hl,hh⟩ := capacity_quarter hp hb
  refine ⟨K,hK,hh,fun η he => hl.trans_le ?_⟩
  have hk := zero_le_one.trans hK
  exact mul_le_mul_of_nonneg_right
    (Real.rpow_le_rpow (by positivity) (div_le_div_of_nonneg_right he.1 (by norm_num))
      (by norm_num)) hk

end Critical.Shield.Frozen

