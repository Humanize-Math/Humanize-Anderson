import FixedMass.RareMarkedCellTail
import FixedMass.RareHeatSchur

/-! The local cell estimate and exterior error of a single tested marked
addition. -/

open Filter Function MeasureTheory Metric PAM4D Set
open scoped BigOperators ENNReal InnerProductSpace Topology FixedMass

namespace FixedMass
noncomputable section

set_option maxHeartbeats 2300000 in
/-- On the compact window only the active cells contribute. The remainder
is controlled by the exterior mass of the marked test and the global mass
of the solution. -/
theorem rareMarked_inner_mul_le_of_local_cells {I : Type*} [Fintype I]
    (M : ℝ) (a : Coordinates 4 → ℝ) (ha : Measurable a)
    {K : ℝ} (hK : 0 ≤ K) (hSize : ∀ x, |a x| ≤ K)
    (w u z : EuclideanRealL2)
    (hProd : ⇑z =ᵐ[(volume : Measure (Coordinates 4))] fun x => a x*u x)
    (Q : I → Set (Coordinates 4)) (hQ : ∀ i, MeasurableSet (Q i))
    (hCover : ∀ x ∈ closedBall (0 : Coordinates 4) M, a x ≠ 0 → ∃ i, x ∈ Q i)
    (C D : I → ℝ) (hC : ∀ i, 0 ≤ C i)
    (hW : ∀ i, Real.sqrt (∫ x in Q i,(w x)^2) ≤ C i)
    (hU : ∀ i, Real.sqrt (∫ x in Q i,(u x)^2) ≤ D i)
    {ε N : ℝ} (hε : 0 ≤ ε)
    (hTail : Real.sqrt (∫ x in (closedBall (0 : Coordinates 4) M)ᶜ,(w x)^2) ≤ ε)
    (hN : ‖u‖ ≤ N) :
    ‖⟪w,z⟫_ℝ‖ ≤ K*(∑ i,C i*D i)+K*ε*N := by
  let R := closedBall (0 : Coordinates 4) M
  let E := R ∩ Function.support a
  let g (x : Coordinates 4) := w x*z x
  have hR : MeasurableSet R := isClosed_closedBall.measurableSet
  have hE : MeasurableSet E := hR.inter (measurableSet_support ha)
  have hG : Integrable g := (Lp.memLp w).integrable_mul (Lp.memLp z)
  have hZMass (S : Set (Coordinates 4)) :
      Real.sqrt (∫ x in S,(z x)^2) ≤ K*Real.sqrt (∫ x in S,(u x)^2) := by
    have hZ : (∫ x in S,(z x)^2) ≤ K^2*(∫ x in S,(u x)^2) := by
      rw [← integral_const_mul]
      refine integral_mono_ae (rareEuclideanL2_integrable_sq z).integrableOn
        ((rareEuclideanL2_integrable_sq u).const_mul _).integrableOn ?_
      filter_upwards [ae_restrict_of_ae hProd] with x hx
      rw [hx,mul_pow]
      refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
      simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) (hSize x) 2
    refine (Real.sqrt_le_sqrt hZ).trans_eq ?_
    rw [Real.sqrt_mul (sq_nonneg K),Real.sqrt_sq hK]
  have hInner : ⟪w,z⟫_ℝ = ∫ x,g x := by
    rw [MeasureTheory.L2.inner_def]
    simp only [RCLike.inner_apply',RCLike.conj_to_real,g,mul_comm]
  have hNear : (∫ x in R,g x) = ∫ x in E,g x := by
    rw [← integral_indicator hR,← integral_indicator hE]
    apply integral_congr_ae
    filter_upwards [hProd] with x hx
    by_cases hRx : x ∈ R
    · by_cases hAx : a x ≠ 0
      · rw [indicator_of_mem hRx,indicator_of_mem (show x ∈ E from ⟨hRx,hAx⟩)]
      · rw [indicator_of_mem hRx,indicator_of_not_mem (show x ∉ E from fun he => hAx he.2)]
        change w x*z x = 0
        rw [hx,not_ne_iff.mp hAx,zero_mul,mul_zero]
    · rw [indicator_of_not_mem hRx,indicator_of_not_mem (show x ∉ E from fun he => hRx he.1)]
  have hNearBound : |∫ x in R,g x| ≤ K*(∑ i,C i*D i) := by
    rw [hNear]
    have hCover' : E ⊆ ⋃ i, Q i := fun x hx => mem_iUnion.mpr (hCover x hx.1 hx.2)
    have h := rareCell_integral_mul_on_finite_cover_le E hE Q hQ hCover' w z
    calc
      _ ≤ ∑ i, Real.sqrt (∫ x in Q i,(w x)^2)*Real.sqrt (∫ x in Q i,(z x)^2) := h
      _ ≤ ∑ i, C i*(K*D i) := Finset.sum_le_sum fun i _ =>
        mul_le_mul (hW i) ((hZMass (Q i)).trans (mul_le_mul_of_nonneg_left (hU i) hK))
          (Real.sqrt_nonneg _) (hC i)
      _ = _ := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun _ _ => by ring
  have hOutsideU : Real.sqrt (∫ x in Rᶜ,(u x)^2) ≤ N := by
    have h := setIntegral_le_integral (rareEuclideanL2_integrable_sq u) (.of_forall fun x => sq_nonneg (u x))
      (s := Rᶜ)
    rw [rareL2_integral_sq] at h
    exact ((Real.sqrt_le_sqrt h).trans_eq (Real.sqrt_sq (norm_nonneg _))).trans hN
  have hOutBound : |∫ x in Rᶜ,g x| ≤ K*ε*N := by
    have hNorm := norm_integral_le_integral_norm (μ := volume.restrict Rᶜ) g
    change ‖∫ x in Rᶜ,g x‖ ≤ ∫ x in Rᶜ, ‖g x‖ at hNorm
    simp only [Real.norm_eq_abs] at hNorm
    refine hNorm.trans ((rare_cell_integral_abs_mul_le Rᶜ w z).trans ?_)
    refine (mul_le_mul hTail ((hZMass Rᶜ).trans (mul_le_mul_of_nonneg_left hOutsideU hK))
      (Real.sqrt_nonneg _) hε).trans_eq ?_
    ring
  rw [hInner,Real.norm_eq_abs,← integral_add_compl hR hG]
  exact (abs_add_le _ _).trans (add_le_add hNearBound hOutBound)

end
end FixedMass
