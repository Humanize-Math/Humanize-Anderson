import FixedMass.RareWeightedL2Bound
import FixedMass.RareLinearDiagonal

/-! The finitely many coarse scales are absorbed into the same weighted
estimate by a deterministic operator bound. -/

open Filter Function MeasureTheory PAM4D Set
open scoped BigOperators ENNReal InnerProductSpace FixedMass Topology

noncomputable section
namespace FixedMass

theorem norm_rareLinearDiagonal_le {t : ℝ} (ht : 0 < t) (u v : EuclideanRealL2) :
    ‖rareLinearDiagonal ht t u v‖ ≤ (‖u‖/(4*Real.pi*t))*‖v‖ := by
  have hHeat : ‖rareEuclideanHeatAtTime t v‖ ≤ ‖v‖ := by
    rw [rareEuclideanHeatAtTime,dif_pos ht]
    exact ((rareEuclideanHeat ht).le_opNorm v).trans
      ((mul_le_mul_of_nonneg_right (rareEuclideanHeat_norm_le ht) (norm_nonneg _)).trans_eq (one_mul _))
  have hB : 0 ≤ ‖u‖/(4*Real.pi*t) := by positivity
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hHeat hB)
  refine Lp.norm_le_mul_norm_of_ae_le_mul ?_
  filter_upwards [rareLinearDiagonal_coe (t := t) ht u v,ae_rareEuclideanHeatAtTime_norm_le_inverse_time ht u]
    with x h₁ h₂
  rw [h₁,norm_mul]
  exact mul_le_mul_of_nonneg_right h₂ (norm_nonneg _)

theorem weighted_coarseScale_error_bound {t : ℝ} (ht : 0 < t)
    (S : EuclideanRealL2 →L[ℝ] EuclideanRealL2) (h u v : EuclideanRealL2) :
    let H := rareEuclideanHeatAtTime t
    ‖⟪S u,v⟫_ℝ-(∫ x,h x*(H u x*H v x))‖ ≤
      (‖S‖+‖h‖/(4*Real.pi*t))*‖u‖*‖v‖ := by
  intro H
  rw [← rareLinearDiagonal_inner ht u v h]
  refine (norm_sub_le _ _).trans ?_
  have hS := (norm_inner_le_norm (𝕜 := ℝ) (S u) v).trans
    (mul_le_mul_of_nonneg_right (S.le_opNorm u) (norm_nonneg _))
  have hV := (norm_inner_le_norm (𝕜 := ℝ) (rareLinearDiagonal ht t u v) h).trans
    (mul_le_mul_of_nonneg_right (norm_rareLinearDiagonal_le ht u v) (norm_nonneg _))
  exact (add_le_add hS hV).trans_eq (by ring)

set_option maxHeartbeats 1500000 in
theorem exists_weighted_coarseScales_extension
    (η t : ℕ → ℝ) (hη : ∀ j, 0 < η j) (ht : ∀ j, 0 < t j) (p : ℕ)
    (S : ℕ → EuclideanRealL2 →L[ℝ] EuclideanRealL2) (h : EuclideanRealL2)
    (Admissible : EuclideanRealL2 → EuclideanRealL2 → ℝ → ℝ → Prop) {C : ℝ} (hC : 0 ≤ C) :
    let H (j : ℕ) := rareEuclideanHeatAtTime (t j)
    let E (j : ℕ) (u v : EuclideanRealL2) := ‖⟪S j u,v⟫_ℝ-(∫ x,h x*(H j u x*H j v x))‖
    (∀ᶠ j in atTop, ∀ (u v : EuclideanRealL2) (A B : ℝ), Admissible u v A B → 0 ≤ A → 0 ≤ B →
      (∀ᵐ x ∂(volume : Measure (Coordinates 4)), (1+‖x‖)^12*‖u x‖ ≤ A) →
      (∀ᵐ x ∂(volume : Measure (Coordinates 4)), (1+‖x‖)^12*‖v x‖ ≤ B) →
      E j u v ≤ C*(η j)^2*((j:ℝ)+1)^p*A*B) →
    ∃ C' ≥ 0, ∀ (j : ℕ) (u v : EuclideanRealL2) (A B : ℝ), Admissible u v A B → 0 ≤ A → 0 ≤ B →
      (∀ᵐ x ∂(volume : Measure (Coordinates 4)), (1+‖x‖)^12*‖u x‖ ≤ A) →
      (∀ᵐ x ∂(volume : Measure (Coordinates 4)), (1+‖x‖)^12*‖v x‖ ≤ B) →
      E j u v ≤ C'*(η j)^2*((j:ℝ)+1)^p*A*B := by
  intro H E hLate
  obtain ⟨J,hJ⟩ := eventually_atTop.1 hLate
  obtain ⟨D,hD,hNorm⟩ := exists_rareWeightedL2_bound
  let K (j : ℕ) := (‖S j‖+‖h‖/(4*Real.pi*t j))*D^2
  have hK (j : ℕ) : 0 ≤ K j := by dsimp only [K]; have := ht j; positivity
  let d (j : ℕ) := (η j)^2*((j:ℝ)+1)^p
  have hd (j : ℕ) : 0 < d j := by dsimp only [d]; have := hη j; positivity
  let C₀ := ∑ j ∈ Finset.range J,K j/d j
  have hC₀ : 0 ≤ C₀ := Finset.sum_nonneg fun j _ ↦ div_nonneg (hK j) (hd j).le
  refine ⟨C+C₀,add_nonneg hC hC₀,fun j u v A B hAdmissible hA hB hu hv ↦ ?_⟩
  suffices hh : E j u v ≤ (C+C₀)*d j*A*B by
    simpa only [d,mul_assoc] using hh
  have hdAB : 0 ≤ d j*(A*B) := mul_nonneg (hd j).le (mul_nonneg hA hB)
  have hMono (x : ℝ) (hx : x ≤ C+C₀) : x*d j*A*B ≤ (C+C₀)*d j*A*B := by
    simpa only [mul_assoc] using mul_le_mul_of_nonneg_right hx hdAB
  by_cases hj : J ≤ j
  · have hh : E j u v ≤ C*d j*A*B := by
      simpa only [d,mul_assoc] using hJ j hj u v A B hAdmissible hA hB hu hv
    exact hh.trans (hMono C (le_add_of_nonneg_right hC₀))
  · have hJ' : j ∈ Finset.range J := Finset.mem_range.mpr (lt_of_not_ge hj)
    have hCj : K j/d j ≤ C₀ := Finset.single_le_sum (fun i _ ↦ div_nonneg (hK i) (hd i).le) hJ'
    have hMass := weighted_coarseScale_error_bound (ht j) (S j) h u v
    have hUV := mul_le_mul (hNorm u hu) (hNorm v hv) (norm_nonneg _) (mul_nonneg hD hA)
    have hKAB : E j u v ≤ K j*A*B := by
      refine hMass.trans ?_
      have hG : 0 ≤ ‖S j‖+‖h‖/(4*Real.pi*t j) := by have := ht j; positivity
      calc
        _ = (‖S j‖+‖h‖/(4*Real.pi*t j))*(‖u‖*‖v‖) := mul_assoc _ _ _
        _ ≤ (‖S j‖+‖h‖/(4*Real.pi*t j))*(D*A*(D*B)) := mul_le_mul_of_nonneg_left hUV hG
        _ = K j*A*B := by dsimp only [K]; ring
    calc
      _ ≤ K j*A*B := hKAB
      _ = (K j/d j)*d j*A*B := by rw [div_mul_cancel₀ _ (hd j).ne']
      _ ≤ _ := hMono _ (hCj.trans (le_add_of_nonneg_left hC))

end FixedMass
