import PAM4D.StochasticGaussianBlocks
import Mathlib.Probability.Variance

/-! Recover the sixth moment by summing the labelled partitions:
every block pays one small factor for each of its slots. -/
noncomputable section
namespace Critical.Twin
open PAM4D MeasureTheory ProbabilityTheory Filter
open scoped Topology
set_option maxHeartbeats 550000
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

theorem partition_size {n : ℕ} (p : Finset (Finset (Fin n))) (hp : p ∈ slotPartitions n) :
    ∑ b ∈ p, b.card = n := by
  classical
  have hh := (Finset.mem_filter.mp (show p ∈ Finset.univ.filter _ from hp)).2
  have he : p.biUnion (fun b => b) = Finset.univ := by
    ext x
    simp only [Finset.mem_biUnion,Finset.mem_univ,iff_true]
    exact hh.2.2 x
  have hd : (p : Set (Finset (Fin n))).PairwiseDisjoint (fun b => b) := by
    intro b hb c hc hn
    exact hh.2.1 b hb c hc hn
  rw [← Finset.card_biUnion hd,he,Finset.card_univ,Fintype.card_fin]

theorem bound_six {X : Ω → ℝ} {M : ℝ}
    (h : ∀ n : ℕ, 1 ≤ n → n ≤ 6 → |realTestedCumulant μ X n| ≤ M^n) :
    (∫ ω, |X ω|^6 ∂μ) ≤ (slotPartitions 6).card*M^6 := by
  classical
  simp only [show ∀ x : ℝ, |x|^6 = x^6 from fun x => (by
    rw [show (6:ℕ) = 2*3 by decide,pow_mul,sq_abs,pow_mul])]
  rw [realTestedCumulant_moment]
  refine (le_abs_self _).trans ((Finset.abs_sum_le_sum_abs _ _).trans ?_)
  rw [← nsmul_eq_mul,← Finset.sum_const]
  refine Finset.sum_le_sum ?_
  intro p hp
  have hh := (Finset.mem_filter.mp (show p ∈ Finset.univ.filter _ from hp)).2
  rw [Finset.abs_prod]
  refine (Finset.prod_le_prod (fun _ _ => abs_nonneg _) (g:=fun b : Finset (Fin 6) => M^b.card)
    (fun b hb => h b.card (Finset.card_pos.mpr (hh.1 b hb))
      ((Finset.card_le_univ b).trans (Fintype.card_fin _).le))).trans_eq ?_
  rw [Finset.prod_pow_eq_pow_sum,partition_size p hp]

theorem first_two {X : Ω → ℝ} (hi : Integrable X μ) :
    let Z := fun ω => X ω - ∫ x, X x ∂μ
    realTestedCumulant μ Z 1 = 0 ∧
    realTestedCumulant μ Z 2 = variance X μ := by
  intro Z
  have hz : (∫ ω, Z ω ∂μ) = 0 := by
    simp [Z,integral_sub hi (integrable_const _)]
  rw [realTestedCumulant_one,realTestedCumulant_two,hz,zero_pow (by decide : (2:ℕ) ≠ 0),
    sub_zero,variance_eq_integral hi.aemeasurable]
  exact ⟨rfl,rfl⟩

end Critical.Twin
end
