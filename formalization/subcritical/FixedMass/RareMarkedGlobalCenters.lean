import FixedMass.RareCenterLimitConsistency
import FixedMass.RareCenterLocalGeometry
import FixedMass.RareWeakLimitTesting

/-! A single closed center set for all compact tests of each selected
screening scale. -/

open Filter Function MeasureTheory Metric PAM4D Set TopologicalSpace
open scoped ENNReal FixedMass Topology

namespace FixedMass
noncomputable section

theorem exists_global_marked_centers_of_selected_windows
    (A : ℕ → Set (Coordinates 4))
    (hWindow : ∀ M : ℕ, (∀ᶠ n in atTop, A n ∩ closedBall 0 (M : ℝ) = ∅) ∨
      ∃ (C : ℕ → NonemptyCompacts (Coordinates 4)) (S : NonemptyCompacts (Coordinates 4)),
        (∀ᶠ n in atTop, (C n : Set (Coordinates 4)) = A n ∩ closedBall 0 (M : ℝ)) ∧
        Tendsto (fun n => hausdorffDist (C n : Set (Coordinates 4)) S) atTop (𝓝 0)) :
    ∃ (K : ℕ → Set (Coordinates 4)) (S : Set (Coordinates 4)),
      (∀ M, IsClosed (K M)) ∧ IsClosed S ∧
      (∀ M : ℕ, S ∩ ball 0 (M : ℝ) = K M ∩ ball 0 (M : ℝ)) ∧
      ∀ M : ℕ, ((∀ᶠ n in atTop, A n ∩ closedBall 0 (M : ℝ) = ∅) ∧ K M = ∅) ∨
        ∃ (C : ℕ → NonemptyCompacts (Coordinates 4)) (T : NonemptyCompacts (Coordinates 4)),
          (∀ᶠ n in atTop, (C n : Set (Coordinates 4)) = A n ∩ closedBall 0 (M : ℝ)) ∧
          (T : Set (Coordinates 4)) = K M ∧
          Tendsto (fun n => hausdorffDist (C n : Set (Coordinates 4)) T) atTop (𝓝 0) := by
  have h (M : ℕ) : ∃ K : Set (Coordinates 4), IsClosed K ∧
      (((∀ᶠ n in atTop, A n ∩ closedBall 0 (M : ℝ) = ∅) ∧ K = ∅) ∨
        ∃ (C : ℕ → NonemptyCompacts (Coordinates 4)) (T : NonemptyCompacts (Coordinates 4)),
          (∀ᶠ n in atTop, (C n : Set (Coordinates 4)) = A n ∩ closedBall 0 (M : ℝ)) ∧
          (T : Set (Coordinates 4)) = K ∧
          Tendsto (fun n => hausdorffDist (C n : Set (Coordinates 4)) T) atTop (𝓝 0)) := by
    rcases hWindow M with hEmpty | ⟨C,T,hC,hT⟩
    · exact ⟨∅,isClosed_empty,.inl ⟨hEmpty,rfl⟩⟩
    · exact ⟨T,T.isCompact.isClosed,.inr ⟨C,T,hC,rfl,hT⟩⟩
  choose K hClosed hLimit using h
  have hHaus (M : ℕ) := tendsto_rareSelectedCenters_hausdorffEdist
    (fun n => A n ∩ closedBall 0 (M : ℝ)) (K M) (hLimit M)
  obtain ⟨_,hGlobal,hAgree⟩ := rareWindowLimits_compatible A 0 K hClosed hHaus
  exact ⟨K,⋃ M,K M,hClosed,hGlobal,hAgree,hLimit⟩

theorem exists_rareWeakPDETest_cutoff (k : RareWeakPDETest) :
    ∃ (χ : Coordinates 4 → ℝ) (R : ℕ), Continuous χ ∧ HasCompactSupport χ ∧
      (∀ x, 0 ≤ χ x) ∧ (∀ x, χ x ≤ 1) ∧
      (∀ x, χ x ≠ 0 → x ∈ closedBall 0 (R : ℝ)) ∧
      ∀ᵐ x ∂(volume : Measure (Coordinates 4)), χ x ≠ 1 → k.asLp x = 0 := by
  obtain ⟨M,hM⟩ := k.compact.isBounded.subset_closedBall (0 : Coordinates 4)
  obtain ⟨R,hR⟩ := exists_nat_gt (M+1)
  let χ (x : Coordinates 4) := max 0 (min 1 ((R:ℝ)-‖x‖))
  have hχ : Continuous χ := continuous_const.max (continuous_const.min (continuous_const.sub continuous_norm))
  have hχ₀ (x : Coordinates 4) : 0 ≤ χ x := le_max_left _ _
  have hχ₁ (x : Coordinates 4) : χ x ≤ 1 := max_le zero_le_one (min_le_left _ _)
  have hs (x : Coordinates 4) (hx : χ x ≠ 0) : x ∈ closedBall 0 (R : ℝ) := by
    rw [mem_closedBall,dist_zero_right]
    by_contra! h
    exact hx (max_eq_left ((min_le_right _ _).trans (sub_nonpos.mpr h.le)))
  have hχc : HasCompactSupport χ := (isCompact_closedBall _ _).of_isClosed_subset isClosed_closure
    (closure_minimal hs isClosed_closedBall)
  refine ⟨χ,R,hχ,hχc,hχ₀,hχ₁,hs,?_⟩
  have hAE : ⇑k.asLp =ᵐ[(volume : Measure (Coordinates 4))] k.value := MemLp.coeFn_toLp _
  filter_upwards [hAE] with x hx hχx
  rw [hx]
  by_contra hActive
  apply hχx
  have hX := hM (subset_tsupport _ hActive)
  rw [mem_closedBall,dist_zero_right] at hX
  change max (0:ℝ) (min 1 ((R:ℝ)-‖x‖)) = 1
  rw [min_eq_left (by linarith only [hR,hX]),max_eq_right zero_le_one]

theorem rareAddedPotential_test_integral_eq_of_local_centers
    {A D : Set (Coordinates 4)} (hA : IsClosed A) (hD : IsClosed D)
    {R M η B : ℝ} (hM : R+2*B*η < M)
    (hSame : A ∩ ball 0 M = D ∩ ball 0 M)
    (k u : EuclideanRealL2)
    (hK : ∀ᵐ x ∂(volume : Measure (Coordinates 4)), x ∉ closedBall 0 R → k x = 0) :
    (∫ x,rareAddedPotential A η B x*(k x*u x)) =
      ∫ x,rareAddedPotential D η B x*(k x*u x) := by
  apply integral_congr_ae
  filter_upwards [hK] with x hx
  by_cases h : x ∈ closedBall (0 : Coordinates 4) R
  · have hAgree (y : Coordinates 4) (hy : y ∈ ball 0 M) : y ∈ A ↔ y ∈ D := by
      constructor
      · intro hY
        have hPair : y ∈ A ∩ ball 0 M := ⟨hY,hy⟩
        rw [hSame] at hPair
        exact hPair.1
      · intro hY
        have hPair : y ∈ D ∩ ball 0 M := ⟨hY,hy⟩
        rw [← hSame] at hPair
        exact hPair.1
    rw [rareAddedPotential_eq_of_local_centers_agreement hA hD h hM hAgree]
  · rw [hx h,zero_mul,mul_zero,mul_zero]

end
end FixedMass
