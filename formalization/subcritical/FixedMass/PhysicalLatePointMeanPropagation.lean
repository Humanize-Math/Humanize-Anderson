import FixedMass.PhysicalNonlinearPointSuffix

/-! The uncentered late-stage mean retains each physical increment.
With a bounded number of comparable stages, their first moments
control the difference of the endpoint means. -/

open Filter Function MeasureTheory PAM4D Set
open scoped BigOperators FixedMass Interval

noncomputable section
namespace FixedMass

set_option maxHeartbeats 1300000 in
theorem abs_integral_physicalNormalizedPoint_suffix_sub_le
    {Ω : Type*} [MeasurableSpace Ω] {ℓ n : ℕ} {m r₀ θ δ b : ℝ}
    (hm : 0 < m) (hr₀ : 0 < r₀) (hθ : 0 < θ) (hδ : 0 < δ)
    (U : ScreeningPotentialSection Ω) (q : Fin (ℓ+n) → ScreeningRadius)
    {μ : Measure (Ω × (Fin (ℓ+n) → UnitTorusCandidate))} [IsFiniteMeasure μ]
    (a : Fin (n+1) → ℝ) (ha : Monotone a) (hab : a (Fin.last n) ≤ b)
    (R : ℝ) (x y : UnitTorus) (A B : ℝ) (hB : 0 ≤ B) :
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
    (∀ i : Fin n, (∫ p, |X i.castSucc (a i.castSucc) (a i.succ) p| ∂μ) ≤ A) →
    (∀ i : Fin n, (∫ p, |Y i p| ∂μ) ≤ B) →
    (∫ p, |X (Fin.last n) (a (Fin.last n)) b p| ∂μ) ≤ A →
    |(∫ p, V (Fin.last n) b p ∂μ)-(∫ p, V 0 (a 0) p ∂μ)| ≤ ((n:ℝ)+1)*(A+B) := by
  intro U' hPost hG hLast V X Y hX hY hEnd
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
  have hIB : Integrable (V (Fin.last n) b) μ :=
    hI _ _ (hLast.mono (fun _ hp ↦ hp b ⟨hab,le_rfl⟩))
  have hIL : Integrable (X (Fin.last n) (a (Fin.last n)) b) μ :=
    (hIB.sub (hI _ _ (hPost (Fin.last n)))).congr hFlowLast.symm
  let Z (i : Fin n) (p : Ω × (Fin (ℓ+n) → UnitTorusCandidate)) :=
    X i.castSucc (a i.castSucc) (a i.succ) p+Y i p
  have hZ (i : Fin n) : Integrable (Z i) μ := (hIS i).add (hIY i)
  have hStep : (fun p ↦ V (Fin.last n) b p - V 0 (a 0) p) =ᵐ[μ]
      fun p ↦ X (Fin.last n) (a (Fin.last n)) b p+∑ i, Z i p := by
    filter_upwards [ae_all_iff.2 hFlowStage,hFlowLast] with p hp hLast'
    have hP (i : Fin n) : Z i p = V i.succ (a i.succ) p - V i.castSucc (a i.castSucc) p := by
      change X i.castSucc (a i.castSucc) (a i.succ) p+Y i p = _
      rw [hp i]
      dsimp only [Y]
      ring
    simp only [hP,hLast',sum_fin_successive_sub (fun i ↦ V i (a i) p)]
    ring
  have hEq : (∫ p, V (Fin.last n) b p ∂μ)-(∫ p, V 0 (a 0) p ∂μ) =
      (∫ p, X (Fin.last n) (a (Fin.last n)) b p ∂μ)+∑ i, (∫ p, Z i p ∂μ) := by
    rw [← integral_sub hIB (hI _ _ (hPost 0)),integral_congr_ae hStep,
      integral_add hIL (integrable_finset_sum _ (fun i _ ↦ hZ i)),integral_finset_sum _ (fun i _ ↦ hZ i)]
  have hSZ (i : Fin n) : |∫ p, Z i p ∂μ| ≤ A+B := by
    rw [show (∫ p, Z i p ∂μ) = (∫ p, X i.castSucc (a i.castSucc) (a i.succ) p ∂μ)+∫ p, Y i p ∂μ
      from integral_add (hIS i) (hIY i)]
    exact (abs_add _ _).trans (add_le_add
      (abs_integral_le_integral_abs.trans (hX i)) (abs_integral_le_integral_abs.trans (hY i)))
  rw [hEq]
  calc
    _ ≤ A+∑ i, |∫ p, Z i p ∂μ| := (abs_add _ _).trans
      (add_le_add (abs_integral_le_integral_abs.trans hEnd) (Finset.abs_sum_le_sum_abs _ _))
    _ ≤ A+∑ _ : Fin n, (A+B) := add_le_add_left (Finset.sum_le_sum (fun i _ ↦ hSZ i)) _
    _ ≤ _ := by
      simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
      linarith only [hB]

end FixedMass
