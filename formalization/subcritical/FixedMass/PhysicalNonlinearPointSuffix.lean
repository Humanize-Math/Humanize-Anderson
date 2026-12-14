import FixedMass.PhysicalNonlinearPointFTC
import FixedMass.PhysicalNonlinearCenteredPath
import FixedMass.NonlinearGeometricScaleTail

/-! The exact centered pointwise difference along the physical suffix.
Every term is evaluated under the common law of the whole path. -/

open Filter Function MeasureTheory PAM4D Set
open scoped BigOperators ENNReal FixedMass Interval

noncomputable section
namespace FixedMass

theorem integrable_physicalNormalizedPointPath_of_gap
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]
    {m r₀ θ δ : ℝ} (hm : 0 < m) (hr₀ : 0 < r₀) (hθ : 0 < θ) (hδ : 0 < δ)
    (U : ScreeningPotentialSection Ω) (R v : ℝ) (x y : UnitTorus)
    (hGap : ∀ᵐ p ∂μ, physicalScreeningGapAt m hm (mul_pos hr₀ (Real.exp_pos v)) δ (U.operator p)) :
    Integrable (fun p ↦ R^6*(physicalHeatSmoothedKernel hθ
      (ordinaryEffectivePath hm r₀ U.operator v p) (x,y)).re) μ := by
  have hτ : 0 < θ/2 := div_pos hθ (by norm_num)
  let F := physicalMixedHeatTensorFunctional (fun _ : Unit ↦ R^6)
    (fun _ ↦ unitTorusRealHeatBump hτ x) (fun _ ↦ unitTorusRealHeatBump hτ y)
    (fun _ ↦ θ/2) (fun _ ↦ θ/2) (fun _ ↦ hτ.le) (fun _ ↦ hτ.le)
  have hF (A : UnitTorusOperator) : F A = R^6*(physicalHeatSmoothedKernel hθ A (x,y)).re := by
    have h := physicalMixedHeatTensorFunctional_pointKernel hτ hτ R x y A
    rw [physicalHeatSmoothedKernel_congr_time (add_pos hτ hτ) hθ (by ring) A x y] at h
    exact h
  have hI : Integrable (fun p ↦ F (ordinaryEffectivePath hm r₀ U.operator v p)) μ :=
    integrable_physicalMixedHeatTensorFunctional_ordinaryEffectivePath_of_gap hm hr₀ hδ U v hGap _ _ _ _ _ _ _
  simpa only [hF] using hI

set_option maxHeartbeats 1300000 in
theorem ae_centered_physicalNormalizedPoint_suffix_telescope
    {Ω : Type*} [MeasurableSpace Ω] {ℓ n : ℕ} {m r₀ θ δ b : ℝ}
    (hm : 0 < m) (hr₀ : 0 < r₀) (hθ : 0 < θ) (hδ : 0 < δ)
    (U : ScreeningPotentialSection Ω) (q : Fin (ℓ+n) → ScreeningRadius)
    {μ : Measure (Ω × (Fin (ℓ+n) → UnitTorusCandidate))} [IsFiniteMeasure μ]
    (a : Fin (n+1) → ℝ) (ha : Monotone a) (hab : a (Fin.last n) ≤ b)
    (R : ℝ) (x y : UnitTorus) :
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
    ∀ᵐ p ∂μ, centeredKernelStatistic μ (V (Fin.last n) b) p-centeredKernelStatistic μ (V 0 (a 0)) p =
      centeredKernelStatistic μ (X (Fin.last n) (a (Fin.last n)) b) p +
      ∑ i : Fin n, (centeredKernelStatistic μ (X i.castSucc (a i.castSucc) (a i.succ)) p+
        centeredKernelStatistic μ (Y i) p) := by
  intro U' hPost hG hLast V X Y
  have hI (i : Fin (n+1)) (v : ℝ)
      (h : ∀ᵐ p ∂μ, physicalScreeningGapAt m hm (mul_pos hr₀ (Real.exp_pos v)) δ ((U' i).operator p)) :
      Integrable (V i v) μ :=
    integrable_physicalNormalizedPointPath_of_gap hm hr₀ hθ hδ (U' i) R v x y h
  have hA (i : Fin n) : a i.castSucc ≤ a i.succ := ha (Nat.le_succ i.val)
  have hFlow (i : Fin (n+1)) (u v : ℝ) (huv : u ≤ v)
      (h : ∀ᵐ p ∂μ, ∀ t ∈ Icc u v,
        physicalScreeningGapAt m hm (mul_pos hr₀ (Real.exp_pos t)) δ ((U' i).operator p)) :
      X i u v =ᵐ[μ] fun p ↦ V i v p-V i u p := by
    filter_upwards [h] with p hp
    have hU (t : ℝ) (ht : t ∈ Icc u v) :=
      physicalScreeningGapAt_isUnit_cutoffGreenLog hm hδ hr₀ (U' i) p t (hp t ht)
    have hEq := physicalNormalizedPointFlow_interval_eq_sub hm hr₀ hθ huv (U' i) R x y p hU
    dsimp only [V,X] at *
    rwa [mul_sub] at hEq
  have hFlowLast := hFlow (Fin.last n) _ _ hab hLast
  have hFlowStage (i : Fin n) := hFlow i.castSucc _ _ (hA i) (hG i)
  have hPre (i : Fin n) : Integrable (V i.castSucc (a i.succ)) μ :=
    hI _ _ ((hG i).mono (fun _ hp ↦ hp (a i.succ) ⟨hA i,le_rfl⟩))
  have hIS (i : Fin n) : Integrable (X i.castSucc (a i.castSucc) (a i.succ)) μ :=
    ((hPre i).sub (hI _ _ (hPost i.castSucc))).congr (hFlowStage i).symm
  have hIY (i : Fin n) : Integrable (Y i) μ := (hI _ _ (hPost i.succ)).sub (hPre i)
  have hIL : Integrable (X (Fin.last n) (a (Fin.last n)) b) μ :=
    ((hI _ _ (hLast.mono (fun _ hp ↦ hp b ⟨hab,le_rfl⟩))).sub (hI _ _ (hPost (Fin.last n)))).congr hFlowLast.symm
  let Z : Option (Fin n) → (Ω × (Fin (ℓ+n) → UnitTorusCandidate)) → ℝ
    | none => X (Fin.last n) (a (Fin.last n)) b
    | some i => fun p ↦ X i.castSucc (a i.castSucc) (a i.succ) p+Y i p
  have hZ (i : Option (Fin n)) : Integrable (Z i) μ := by
    cases i with
    | none => exact hIL
    | some i => exact (hIS i).add (hIY i)
  have hStep : ∀ᵐ p ∂μ, V (Fin.last n) b p - V 0 (a 0) p = ∑ i, Z i p := by
    filter_upwards [ae_all_iff.2 hFlowStage,hFlowLast] with p hp hLast'
    have hP (i : Fin n) : Z (some i) p = V i.succ (a i.succ) p - V i.castSucc (a i.castSucc) p := by
      change X i.castSucc (a i.castSucc) (a i.succ) p+Y i p = _
      rw [hp i]
      dsimp only [Y]
      ring
    rw [Fintype.sum_option]
    simp only [hP,Z,hLast',sum_fin_successive_sub (fun i ↦ V i (a i) p)]
    ring
  filter_upwards [ae_centeredKernelStatistic_finite_increment_sum (V 0 (a 0)) (V (Fin.last n) b)
    Z (hI _ _ (hPost 0)) hZ hStep] with p hp
  rw [hp,Fintype.sum_option]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  exact centeredKernelStatistic_add (hIS i) (hIY i) p

end FixedMass
