import Critical.TangentFlowPulseStep

noncomputable section
namespace Critical.Shield.Alarm.OffBall.Source.Arc
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Method Set Mass Function
open scoped FixedMass Topology InnerProductSpace ENNReal NNReal
local instance arcWideWeightFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
local instance : TopologicalSpace.SeparableSpace UnitTorusL2 := separableSpace_unitTorusL2
set_option maxHeartbeats 960000

variable {Z : Type} [MeasurableSpace Z] {μ : Measure Z}
  {F G : Z → ℝ} {a b d A B C D w s t : ℝ} {p : ℕ}


theorem weight_span {c : ℝ} (hc : 1 ≤ c) (hw : 0 < w) (hs : 0 < s) (hu : s ≤ c*w) (x y : UnitTorus) :
    weight s x y ≤ c^16*weight w x y := by
  have hc' := zero_lt_one.trans_le hc
  have hh : 1+dist x y/w ≤ c*(1+dist x y/s) := by
    have hg : dist x y/w ≤ c*(dist x y/s) := by
      rw [← mul_div_assoc,div_le_div_iff₀ hw hs]
      linarith only [mul_le_mul_of_nonneg_left hu (dist_nonneg (x := x) (y := y))]
    linarith
  have he := pow_le_pow_left₀ (by positivity) hh 16
  rw [mul_pow] at he
  unfold weight physicalNonlinearWeight
  rw [← one_div,← one_div,← mul_div_assoc,mul_one,div_le_div_iff₀ (by positivity) (by positivity),one_mul]
  exact he

theorem span_heat :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ {w r t : ℝ}, 0 < w → w ≤ r → r ≤ 8*w → r ≤ 1 →
      r^2/16 ≤ t → t ≤ r^2/4 →
      ∀ x y : UnitTorus, ‖torusHeatKernel 1 t (x,y)‖ ≤ B*w⁻¹^4*weight w x y := by
  obtain ⟨B,hB,h⟩ := heat_bound
  refine ⟨B*8^16,by positivity,?_⟩
  intro w r t hw hr hr' hu h₀ h₁ x y
  have hp := hw.trans_le hr
  have hh := pow_le_pow_left₀ (inv_nonneg.mpr hp.le) (by simpa only [one_div] using one_div_le_one_div_of_le hw hr : r⁻¹ ≤ w⁻¹) 4
  refine (h hp hu h₀ h₁ x y).trans ?_
  refine (mul_le_mul (mul_le_mul_of_nonneg_left hh hB)
    (weight_span (by norm_num) hw hp hr' x y) (weight_pos hp _ _).le (by positivity)).trans_eq ?_
  ring

theorem span_kernel :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ {G : KineticMatrix} (hG : matrixCube G (1/8))
      {l w : ℝ}, 0 < w → w ≤ Real.exp l → Real.exp l ≤ 8*w →
      Real.exp l ≤ 1 → 2*Real.pi*Real.exp l ≤ 1 → ∀ x y,
      ‖Force.kernel (matrixHeat G hG) l (x,y)‖ ≤ B*w⁻¹^2*weight w x y := by
  obtain ⟨D,γ,hD,hγ,h⟩ := Gaussian.kernel_bound
  have hh := loss_nonneg γ
  refine ⟨D*loss γ*8^16,by positivity,?_⟩
  intro G hG l w hw hl hu h₁ hπ x y
  have he := edge_polynomial hγ (Real.exp_pos l) x y
  have h₀ : Real.exp (-γ*(dist x y/Real.exp l)) ≤ loss γ*(8^16*weight w x y) := by
    exact he.trans (mul_le_mul_of_nonneg_left (weight_span (by norm_num) hw (Real.exp_pos l) hu x y) hh)
  have ht := (div_le_div_of_nonneg_left hD (pow_pos hw 2) (pow_le_pow_left₀ hw.le hl 2))
  refine (h hG l h₁ hπ x y).trans ((mul_le_mul ht h₀ (Real.exp_nonneg _) (by positivity)).trans_eq ?_)
  rw [inv_pow]
  ring

variable {V : Z → UnitTorusOperator} {hs : 0 < s} {N : ℝ} [IsProbabilityMeasure μ]

theorem span_uniform (hw : 0 < w) (hb : 0 < b) (ha : 0 ≤ A)
    (ht : w ≤ t) (hu : t ≤ 8*w)
    (hm : ∀ f, Measurable fun z => V z f)
    (h : ∀ z, KernelCost hs t A b (V z)) :
    Entries μ p hs w V (1+8^16*(A*loss b)) := by
  have ht' := hw.trans_le ht
  have hl := loss_nonneg b
  apply Entries.of_uniform hw (by positivity) hm
  intro z x y
  have hk := weight_pos hw x y
  have he := (h z x y).trans
    (mul_le_mul_of_nonneg_left ((edge_polynomial hb ht' x y).trans
      (mul_le_mul_of_nonneg_left (weight_span (by norm_num) hw ht' hu x y) hl)) ha)
  have he' := (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hw.le ht 6)
    (norm_nonneg _)).trans he
  rw [← mul_div_assoc,le_div_iff₀ (by positivity)]
  linarith only [he',hk]

end Critical.Shield.Alarm.OffBall.Source.Arc
