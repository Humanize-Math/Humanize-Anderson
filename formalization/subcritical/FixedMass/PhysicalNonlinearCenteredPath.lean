import FixedMass.PhysicalNonlinearIntegrability

/-! The exact centered decomposition on one full screened law. Neither
the choice of sample nor the centering depends on an increment index. -/

open Filter Function MeasureTheory PAM4D Set
open scoped BigOperators ENNReal FixedMass

noncomputable section
namespace FixedMass

local instance : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

theorem centeredKernelStatistic_add {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {X Y : Ω → ℝ} (hX : Integrable X μ) (hY : Integrable Y μ) (p : Ω) :
    centeredKernelStatistic μ (fun p ↦ X p+Y p) p =
      centeredKernelStatistic μ X p+centeredKernelStatistic μ Y p := by
  simp only [centeredKernelStatistic,integral_add hX hY]
  abel

set_option maxHeartbeats 2600000 in
set_option maxRecDepth 3000 in
theorem ae_centered_physicalOrdinaryMixedHeatTest_suffix_telescope
    {Ω I : Type*} [MeasurableSpace Ω] [Fintype I] {ℓ n : ℕ} {m r₀ α δ b : ℝ}
    (hm : 0 < m) (hr₀ : 0 < r₀) (hα : 0 < α) (hα' : α < 1/2) (hδ : 0 < δ)
    (U : ScreeningPotentialSection Ω) (q : Fin (ℓ+n) → ScreeningRadius)
    {μ : Measure (Ω × (Fin (ℓ+n) → UnitTorusCandidate))} [IsFiniteMeasure μ]
    (a : Fin (n+1) → ℝ) (ha : Monotone a) (hab : a (Fin.last n) ≤ b)
    (hRadius : ∀ i : Fin n, cutoffTime r₀ (a i.succ) = (q (Fin.natAdd ℓ i)).radius^2)
    (c : I → ℝ) (f k : I → C(UnitTorus, ℝ)) (s t : I → ℝ)
    (hs : ∀ i, α*cutoffTime r₀ b ≤ s i) (ht : ∀ i, α*cutoffTime r₀ b ≤ t i) :
    let U' := physicalScreeningSuffixSection m hm U q
    (∀ i : Fin (n+1), ∀ᵐ p ∂μ, physicalScreeningGapAt m hm (mul_pos hr₀ (Real.exp_pos (a i))) δ ((U' i).operator p)) →
    (∀ i : Fin n, ∀ᵐ p ∂μ, ∀ v ∈ Icc (a i.castSucc) (a i.succ),
      physicalScreeningGapAt m hm (mul_pos hr₀ (Real.exp_pos v)) δ ((U' i.castSucc).operator p)) →
    (∀ᵐ p ∂μ, ∀ v ∈ Icc (a (Fin.last n)) b,
      physicalScreeningGapAt m hm (mul_pos hr₀ (Real.exp_pos v)) δ ((U' (Fin.last n)).operator p)) →
    let F := physicalMixedHeatTensorFunctional c f k s t
      (fun i ↦ (mul_pos hα (cutoffTime_pos hr₀ b)).le.trans (hs i))
      (fun i ↦ (mul_pos hα (cutoffTime_pos hr₀ b)).le.trans (ht i))
    let V (i : Fin (n+1)) (v : ℝ) (p : Ω × (Fin (ℓ+n) → UnitTorusCandidate)) :=
      F (ordinaryEffectivePath hm r₀ (U' i).operator v p)
    let X (i : Fin (n+1)) (u v : ℝ) :=
      physicalFrozenNonlinearIntervalTensorTest hm hr₀ hα (U' i) u v c f k s t
    let J (i : Fin n) := physicalOrdinaryStageJumpTest hm hα U q (Fin.natAdd ℓ i) c f k s t
    ∀ᵐ p ∂μ, centeredKernelStatistic μ (V (Fin.last n) b) p-centeredKernelStatistic μ (V 0 (a 0)) p =
      centeredKernelStatistic μ (X (Fin.last n) (a (Fin.last n)) b) p +
      ∑ i : Fin n, (centeredKernelStatistic μ (X i.castSucc (a i.castSucc) (a i.succ)) p+
        centeredKernelStatistic μ (J i) p) := by
  intro U' hPost hG hLast F V X J
  have hI0 : Integrable (V 0 (a 0)) μ :=
    integrable_physicalMixedHeatTensorFunctional_ordinaryEffectivePath_of_gap hm hr₀ hδ (U' 0) (a 0) (hPost 0)
      c f k s t _ _
  have hUp (i : Fin n) : α*cutoffTime r₀ (a i.succ) ≤ α*cutoffTime r₀ b :=
    mul_le_mul_of_nonneg_left (monotone_cutoffTime r₀ ((ha (Fin.le_last _)).trans hab)) hα.le
  have hIFinal : Integrable (X (Fin.last n) (a (Fin.last n)) b) μ :=
    integrable_physicalFrozenNonlinearIntervalTensorTest_of_gap hm hr₀ hδ hα hα' hab (U' (Fin.last n)) hLast c f k s t hs ht
  have hI (i : Fin n) : Integrable (X i.castSucc (a i.castSucc) (a i.succ)) μ :=
    integrable_physicalFrozenNonlinearIntervalTensorTest_of_gap hm hr₀ hδ hα hα' (ha (Nat.le_succ i.val))
      (U' i.castSucc) (hG i) c f k s t (fun j ↦ (hUp i).trans (hs j)) (fun j ↦ (hUp i).trans (ht j))
  have hIJump (i : Fin n) : Integrable (J i) μ := by
    have hPre := (hG i).mono (fun _ hp ↦ hp (a i.succ) ⟨ha (Nat.le_succ i.val),le_rfl⟩)
    have hInt₀ : Integrable (V i.castSucc (a i.succ)) μ :=
      integrable_physicalMixedHeatTensorFunctional_ordinaryEffectivePath_of_gap hm hr₀ hδ
        (U' i.castSucc) (a i.succ) hPre c f k s t _ _
    have hInt₁ : Integrable (V i.succ (a i.succ)) μ :=
      integrable_physicalMixedHeatTensorFunctional_ordinaryEffectivePath_of_gap hm hr₀ hδ
        (U' i.succ) (a i.succ) (hPost i.succ) c f k s t _ _
    apply (hInt₁.sub hInt₀).congr
    filter_upwards with p
    have h := physicalOrdinaryStageJumpTest_eq_operator hm hr₀ hα U q (Fin.natAdd ℓ i) (a i.succ) (hRadius i)
      c f k s t (fun j ↦ (hUp i).trans (hs j)) (fun j ↦ (hUp i).trans (ht j)) p
    simpa only [V,J,ordinaryEffectivePath,U',physicalScreeningSuffixSection,physicalScreeningOnSchedulePrefix_operator,
      Nat.add_succ,Pi.sub_apply] using h.symm
  let Y : Option (Fin n) → (Ω × (Fin (ℓ+n) → UnitTorusCandidate)) → ℝ
    | none => X (Fin.last n) (a (Fin.last n)) b
    | some i => fun p ↦ X i.castSucc (a i.castSucc) (a i.succ) p+J i p
  have hIY (i : Option (Fin n)) : Integrable (Y i) μ := by
    cases i with
    | none => exact hIFinal
    | some i => exact (hI i).add (hIJump i)
  have hPath : ∀ᵐ p ∂μ, V (Fin.last n) b p-V 0 (a 0) p = ∑ i, Y i p := by
    filter_upwards [ae_all_iff.2 hG,hLast] with p hp hpLast
    have hU (i : Fin n) (v : ℝ) (hv : v ∈ Icc (a i.castSucc) (a i.succ)) :=
      physicalScreeningGapAt_isUnit_cutoffGreenLog hm hδ hr₀ (U' i.castSucc) p v (hp i v hv)
    have hUlast (v : ℝ) (hv : v ∈ Icc (a (Fin.last n)) b) :=
      physicalScreeningGapAt_isUnit_cutoffGreenLog hm hδ hr₀ (U' (Fin.last n)) p v (hpLast v hv)
    rw [Fintype.sum_option]
    exact physicalOrdinaryMixedHeatTest_suffix_telescope hm hr₀ hα hα' U q p a ha hab hRadius hU hUlast c f k s t hs ht
  filter_upwards [ae_centeredKernelStatistic_finite_increment_sum (V 0 (a 0)) (V (Fin.last n) b) Y hI0 hIY hPath] with p hp
  rw [hp,Fintype.sum_option]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  exact centeredKernelStatistic_add (hI i) (hIJump i) p

end FixedMass
