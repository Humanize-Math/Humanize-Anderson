import FixedMass.RareRayleighSharedSubsequence
import FixedMass.RareWeakOperator

/-! The screened gap supplies the weak operator subsequence of the
actual centered resolvents and their squares on the shared selection. -/

open Filter Function MeasureTheory Metric PAM4D Set TopologicalSpace
open scoped ENNReal InnerProductSpace Topology FixedMass

noncomputable section
namespace FixedMass
namespace RareRayleighScales

set_option maxHeartbeats 850000
set_option maxRecDepth 3000

local instance : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩
local instance : Fact ((2 : ℝ≥0∞) ≠ ∞) := ⟨by norm_num⟩

theorem centeredInverse_norm_le (d : RareRayleighScales) {m δ : ℝ}
    (hm : 0 < m) (hδ : 0 < δ) (U : ℕ → ℕ → UnitTorusOperator) (j n : ℕ)
    (hU : ∀ x y, ⟪U j n x,y⟫_ℂ = ⟪x,U j n y⟫_ℂ)
    (hGap : ∀ v : UnitTorusDomain, (δ/d.τ j n)*‖(v : UnitTorusL2)‖^2 ≤
      (⟪(v : UnitTorusL2),screenedOperator m (d.τ j n) hm (d.hτ₀ j n) (U j n) v⟫_ℂ).re) :
    ‖d.centeredInverse hm U j n‖ ≤ d.s j n/δ := by
  letI : Fact (0 < d.L n) := d.hL₀ n
  exact (rareCenteredRealize_norm_le (d.periodInverse hm U j n)).trans
    (rareScaledScreenedInverse_norm_le hm (d.hτ₀ j n) hδ (U j n) hU hGap)

private theorem opNorm_le_of_test_limit {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (A : ℕ → H →L[ℝ] H) (R : H →L[ℝ] H) {B : ℝ} (hB : 0 ≤ B)
    (M : ℕ → ℝ) (hM : Tendsto M atTop (𝓝 B))
    (hA : ∀ n, ‖A n‖ ≤ M n)
    (hR : ∀ x y, Tendsto (fun n => ⟪x,A n y⟫_ℝ) atTop (𝓝 ⟪x,R y⟫_ℝ)) :
    ‖R‖ ≤ B := by
  refine R.opNorm_le_bound hB fun y => ?_
  by_cases hy : ‖R y‖ = 0
  · rw [hy]
    exact mul_nonneg hB (norm_nonneg _)
  have hSq : |⟪R y,R y⟫_ℝ| ≤ ‖R y‖*(B*‖y‖) :=
    le_of_tendsto_of_tendsto'
      (continuous_abs.continuousAt.tendsto.comp (hR (R y) y))
      ((hM.mul_const ‖y‖).const_mul ‖R y‖) (fun n =>
        (abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left
          (((A n).le_opNorm y).trans (mul_le_mul_of_nonneg_right (hA n) (norm_nonneg _))) (norm_nonneg _)))
  rw [real_inner_self_eq_norm_sq,abs_of_nonneg (sq_nonneg _),pow_two] at hSq
  exact le_of_mul_le_mul_left hSq (lt_of_le_of_ne (norm_nonneg _) (Ne.symm (show ‖R y‖ ≠ 0 from hy)))

theorem exists_centeredInverse_and_square_weak_subsequence (d : RareRayleighScales)
    {m δ : ℝ} (hm : 0 < m) (hδ : 0 < δ) (U : ℕ → ℕ → UnitTorusOperator)
    (hU : ∀ j n x y, ⟪U j n x,y⟫_ℂ = ⟪x,U j n y⟫_ℂ)
    (hGap : ∀ j n (v : UnitTorusDomain), (δ/d.τ j n)*‖(v : UnitTorusL2)‖^2 ≤
      (⟪(v : UnitTorusL2),screenedOperator m (d.τ j n) hm (d.hτ₀ j n) (U j n) v⟫_ℂ).re) :
    ∃ (θ : ℕ → ℕ) (R S : ℕ → EuclideanRealL2 →L[ℝ] EuclideanRealL2), StrictMono θ ∧ ∀ j,
      ‖R j‖ ≤ (d.η j)^2/δ ∧ ‖S j‖ ≤ ((d.η j)^2/δ)^2 ∧
      (∀ x y, Tendsto (fun n => ⟪x,d.centeredInverse hm U j (θ n) y⟫_ℝ) atTop (𝓝 ⟪x,R j y⟫_ℝ)) ∧
      (∀ x y, Tendsto (fun n => ⟪x,(d.centeredInverse hm U j (θ n) *
        d.centeredInverse hm U j (θ n)) y⟫_ℝ) atTop (𝓝 ⟪x,S j y⟫_ℝ)) := by
  letI : SeparableSpace EuclideanRealL2 :=
    inferInstanceAs (SeparableSpace (Lp ℝ 2 (volume : Measure (Coordinates 4))))
  have hM (j : ℕ) : ∃ K : ℝ, 0 ≤ K ∧ ∀ n, d.s j n ≤ K := by
    obtain ⟨K,hK⟩ := (Metric.isBounded_range_of_tendsto (d.s j) (d.hs j)).subset_closedBall (0 : ℝ)
    have hKK (n : ℕ) : d.s j n ≤ K := by
      have h := hK (mem_range_self n)
      rw [mem_closedBall,dist_zero_right,Real.norm_of_nonneg (d.s_pos j n).le] at h
      exact h
    exact ⟨K,(d.s_pos j 0).le.trans (hKK 0),hKK⟩
  choose K hK hA using hM
  let A (j n : ℕ) := d.centeredInverse hm U j n
  have hNorm (j n : ℕ) : ‖A j n‖ ≤ d.s j n/δ := d.centeredInverse_norm_le hm hδ U j n (hU j n) (hGap j n)
  obtain ⟨θ,R,S,hθ,hLim⟩ := exists_weak_operator_and_square_subsequence_real
    (fun j => K j/δ) (fun j => div_nonneg (hK j) hδ.le) A (fun j n =>
      (hNorm j n).trans (div_le_div_of_nonneg_right (hA j n) hδ.le))
  refine ⟨θ,R,S,hθ,fun j => ⟨?_,?_,(hLim j).2.2.1,(hLim j).2.2.2⟩⟩
  · exact opNorm_le_of_test_limit (fun n => A j (θ n)) (R j) (div_nonneg (sq_nonneg _) hδ.le)
      (fun n => d.s j (θ n)/δ) (((d.hs j).div_const δ).comp hθ.tendsto_atTop)
      (fun n => hNorm j (θ n)) (hLim j).2.2.1
  · exact opNorm_le_of_test_limit (fun n => A j (θ n)*A j (θ n)) (S j) (sq_nonneg _)
      (fun n => (d.s j (θ n)/δ)^2) ((((d.hs j).div_const δ).comp hθ.tendsto_atTop).pow 2)
      (fun n => (norm_mul_le _ _).trans (by
        change ‖A j (θ n)‖*‖A j (θ n)‖ ≤ (d.s j (θ n)/δ)^2
        rw [pow_two]
        exact mul_le_mul (hNorm j (θ n)) (hNorm j (θ n)) (norm_nonneg _)
          (div_nonneg (d.s_pos j (θ n)).le hδ.le))) (hLim j).2.2.2

theorem tendsto_centeredInverse_subsequence
    (d : RareRayleighScales) {m : ℝ} (hm : 0 < m)
    (U : ℕ → ℕ → UnitTorusOperator) (θ : ℕ → ℕ) (hθ : StrictMono θ)
    (R : ℕ → EuclideanRealL2 →L[ℝ] EuclideanRealL2)
    (hR : ∀ j x y, Tendsto (fun n => ⟪x,d.centeredInverse hm U j n y⟫_ℝ) atTop (𝓝 ⟪x,R j y⟫_ℝ)) :
    ∀ j x y, Tendsto (fun n => ⟪x,(d.subsequence θ hθ).centeredInverse hm (fun j n => U j (θ n)) j n y⟫_ℝ)
      atTop (𝓝 ⟪x,R j y⟫_ℝ) := by
  intro j x y
  have h := (hR j x y).comp hθ.tendsto_atTop
  dsimp only [subsequence,Function.comp_def,centeredInverse,periodInverse] at h ⊢
  with_reducible exact h

end RareRayleighScales
end FixedMass
