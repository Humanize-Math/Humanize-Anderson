import FixedMass.PhysicalNonlinearPointSuffix
import FixedMass.NonlinearScheduleRemainder

/-! Sum the actual ordinary and modification pointwise tails on a suffix
whose cutoffs are comparable to the final one. -/

open Filter Function MeasureTheory PAM4D Set
open scoped BigOperators ENNReal FixedMass Interval

noncomputable section
namespace FixedMass

set_option maxHeartbeats 1300000 in
theorem measure_physicalNormalizedPoint_suffix_le
    {Ω : Type*} [MeasurableSpace Ω] {ℓ n : ℕ} {m r₀ θ δ b : ℝ}
    (hm : 0 < m) (hr₀ : 0 < r₀) (hθ : 0 < θ) (hδ : 0 < δ)
    (U : ScreeningPotentialSection Ω) (q : Fin (ℓ+n) → ScreeningRadius)
    {μ : Measure (Ω × (Fin (ℓ+n) → UnitTorusCandidate))} [IsFiniteMeasure μ]
    (a : Fin (n+1) → ℝ) (ha : Monotone a) (hab : a (Fin.last n) ≤ b)
    (R : ℝ) (x y : UnitTorus) {C C' z E : ℝ} (hC : 0 ≤ C) (hC' : 0 ≤ C') (hE : 0 ≤ E) :
    let U' := physicalScreeningSuffixSection m hm U q
    (∀ i : Fin (n+1), ∀ᵐ p ∂μ, physicalScreeningGapAt m hm (mul_pos hr₀ (Real.exp_pos (a i))) δ ((U' i).operator p)) →
    (∀ i : Fin n, ∀ᵐ p ∂μ, ∀ v ∈ Icc (a i.castSucc) (a i.succ),
      physicalScreeningGapAt m hm (mul_pos hr₀ (Real.exp_pos v)) δ ((U' i.castSucc).operator p)) →
    (∀ᵐ p ∂μ, ∀ v ∈ Icc (a (Fin.last n)) b,
      physicalScreeningGapAt m hm (mul_pos hr₀ (Real.exp_pos v)) δ ((U' (Fin.last n)).operator p)) →
    let V (i : Fin (n+1)) (v : ℝ) (p : Ω × (Fin (ℓ+n) → UnitTorusCandidate)) :=
      R^6*(physicalHeatSmoothedKernel hθ (ordinaryEffectivePath hm r₀ (U' i).operator v p) (x,y)).re
    let X (i : Fin (n+1)) (u v : ℝ) (p : Ω × (Fin (ℓ+n) → UnitTorusCandidate)) :=
      ∫ t in u..v, physicalNormalizedPointFlow hm hr₀ hθ (U' i) R x y p t
    let Y (i : Fin n) (p : Ω × (Fin (ℓ+n) → UnitTorusCandidate)) :=
      V i.succ (a i.succ) p - V i.castSucc (a i.succ) p
    (∀ i : Fin n, μ.real {p | C*z^2 < |centeredKernelStatistic μ (X i.castSucc (a i.castSucc) (a i.succ)) p|} ≤ E) →
    (∀ i : Fin n, μ.real {p | C'*z^2 < |centeredKernelStatistic μ (Y i) p|} ≤ E) →
    μ.real {p | C*z^2 < |centeredKernelStatistic μ (X (Fin.last n) (a (Fin.last n)) b) p|} ≤ E →
    μ.real {p | ((n:ℝ)+1)*(C+C')*z^2 <
      |centeredKernelStatistic μ (V (Fin.last n) b) p-centeredKernelStatistic μ (V 0 (a 0)) p|} ≤ ((n:ℝ)+1)*(2*E) := by
  intro U' hPost hG hLast V X Y hX hY hFinal
  let Z : Option (Fin n) → (Ω × (Fin (ℓ+n) → UnitTorusCandidate)) → ℝ
    | none => centeredKernelStatistic μ (X (Fin.last n) (a (Fin.last n)) b)
    | some i => fun p ↦ centeredKernelStatistic μ (X i.castSucc (a i.castSucc) (a i.succ)) p+
        centeredKernelStatistic μ (Y i) p
  let T := (C+C')*z^2
  have hT : T = C*z^2+C'*z^2 := by dsimp only [T]; ring
  have hZ (i : Option (Fin n)) : μ.real {p | T < |Z i p|} ≤ 2*E := by
    cases i with
    | none =>
      refine (measureReal_mono (fun p hp ↦ ?_)).trans (hFinal.trans (by linarith only [hE]))
      rw [hT] at hp
      exact (le_add_of_nonneg_right (mul_nonneg hC' (sq_nonneg _))).trans_lt hp
    | some i =>
      rw [hT]
      refine (measureReal_abs_add_gt_le (centeredKernelStatistic μ (X i.castSucc (a i.castSucc) (a i.succ)))
        (centeredKernelStatistic μ (Y i)) _ _).trans ?_
      exact (add_le_add (hX i) (hY i)).trans_eq (by ring)
  have hTail := measureReal_finset_sum_abs_gt_le Finset.univ Z (fun _ ↦ T) (2*E) (fun i _ ↦ hZ i)
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_option,Fintype.card_fin,nsmul_eq_mul,Nat.cast_succ,T,
    ← mul_assoc] at hTail
  have hEq : ∀ᵐ p ∂μ, centeredKernelStatistic μ (V (Fin.last n) b) p-centeredKernelStatistic μ (V 0 (a 0)) p =
      ∑ i, Z i p := by
    filter_upwards [ae_centered_physicalNormalizedPoint_suffix_telescope hm hr₀ hθ hδ U q a ha hab R x y
      hPost hG hLast] with p hp
    rw [Fintype.sum_option]
    exact hp
  have hEvents : {p | ((n:ℝ)+1)*(C+C')*z^2 <
      |centeredKernelStatistic μ (V (Fin.last n) b) p-centeredKernelStatistic μ (V 0 (a 0)) p|} =ᵐ[μ]
      {p | ((n:ℝ)+1)*(C+C')*z^2 < |∑ i, Z i p|} := by
    filter_upwards [hEq] with p hp
    change (((n:ℝ)+1)*(C+C')*z^2 <
      |centeredKernelStatistic μ (V (Fin.last n) b) p-centeredKernelStatistic μ (V 0 (a 0)) p|) =
      (((n:ℝ)+1)*(C+C')*z^2 < |∑ i, Z i p|)
    rw [hp]
  rw [measureReal_congr hEvents]
  simpa only [mul_assoc] using hTail

end FixedMass
