import FixedMass.RareRoughProfileRowBound

/-! The selected local square envelope and the Morrey heat estimate
give the sharp local L² size of the smoothed effective potential. -/

open Filter Function MeasureTheory Metric PAM4D Set
open scoped BigOperators ENNReal FixedMass Topology

noncomputable section
namespace FixedMass

set_option maxHeartbeats 2700000 in
theorem exists_rareRoughProfile_local_morrey_product_bound
    {α ω : ℝ} (hα : α < 1) (hω : 0 ≤ ω) (hω' : ω ≤ 1) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ {η M M₀ H : ℝ}, 0 < η → 0 ≤ M → 0 ≤ M₀ → 0 ≤ H →
      ∀ (T : Coordinates 4 → Coordinates 4 → ℂ) (u v : EuclideanRealL2),
      (∀ x, Measurable (T x)) →
      (∀ (x : Coordinates 4) {d : ℝ}, 0 < d →
        (∫ y in closedBall x d, u y ^ (2:ℕ)) ≤ M₀*d^(2*ω)) →
      let f y := rareEuclideanHeatFn ((1-α)*η^2) u y
      let F x y := η^6*(1+dist x y/η)^16*‖T x y‖
      (∀ᵐ x ∂(volume : Measure (Coordinates 4)), v x = (∫ y,T x y*(f y:ℂ)).re) →
      (∃ K : ℝ, 0 ≤ K ∧ ∀ x y, F x y ≤ K) →
      (∀ Q : Finset (Fin 4 → ℤ),
        (∀ i ∈ Q, ‖rareRoughLatticePoint η i‖ ≤ M+η) →
        (∑ i ∈ Q, (rareRoughCellLimitSupremum η F (rareRoughLatticePoint η i))^2) ≤ H) →
      (∫ x in closedBall (0:Coordinates 4) M, (v x)^2) ≤
        C*M₀*(η^ω/η^2)^2*H := by
  obtain ⟨B,hB,hHeat⟩ := exists_rareEuclideanHeat_pointwise_of_morrey
  obtain ⟨D,hD,hPoint⟩ := exists_rareRoughProfile_cell_product_bound
  let a := Real.sqrt (1-α)
  have ha : 0 < a := Real.sqrt_pos.mpr (sub_pos.mpr hα)
  let A := a^ω/a^2
  have hA : 0 ≤ A := div_nonneg (Real.rpow_nonneg ha.le _) (sq_nonneg _)
  let C := 16*D^2*B*A^2
  have hC : 0 ≤ C := by dsimp only [C]; positivity
  refine ⟨C,hC,?_⟩
  intro η M M₀ H hη hM hM₀ hH T u v hT hMor f F hv hKernel hPoly
  obtain ⟨K,hK,hKernel⟩ := hKernel
  obtain ⟨Q,hQ,hCover⟩ := exists_rareRough_lattice_cover hη hM
  let J := Real.sqrt (B*M₀)*A*(η^ω/η^2)
  have hJ : 0 ≤ J := by dsimp only [J]; positivity
  have hScale : (a*η)^2 = (1-α)*η^2 := by rw [mul_pow,Real.sq_sqrt (sub_nonneg.mpr hα.le)]
  have hVB (y : Coordinates 4) : ‖(f y:ℂ)‖ ≤ J := by
    rw [Complex.norm_real]
    have h := hHeat u hω hω' hM₀ hMor y (mul_pos ha hη)
    have he : rareEuclideanHeatFn ((a*η)^2) u y = f y := by unfold f; rw [hScale]
    rw [he,Real.mul_rpow ha.le hη.le,mul_pow,mul_div_mul_comm] at h
    exact h.trans_eq (by simp only [J,A,mul_assoc])
  have hfMeas : Measurable (fun y ↦ (f y:ℂ)) :=
    Complex.continuous_ofReal.measurable.comp (rareEuclideanHeatFn_measurable ((1-α)*η^2) u)
  have hLocal (i : Fin 4 → ℤ) (hi : i ∈ Q) :
      ∀ᵐ x ∂(volume : Measure (Coordinates 4)),
        x ∈ closedBall (rareRoughLatticePoint η i) η →
          ‖v x‖ ≤ (D*J/η^2)*rareRoughCellLimitSupremum η F (rareRoughLatticePoint η i) := by
    filter_upwards [hv] with x hx hx'
    rw [hx,Real.norm_eq_abs]
    exact (Complex.abs_re_le_norm _).trans (hPoint hη T (fun y ↦ (f y:ℂ)) (fun x ↦ (hT x).mul hfMeas)
      hK hJ hVB hKernel i x hx')
  calc
    _ ≤ (2*η)^4*(D*J/η^2)^2*(∑ i ∈ Q, (rareRoughCellLimitSupremum η F (rareRoughLatticePoint η i))^2) :=
      rareRough_integral_sq_le_sum_cells hη hM (by positivity) Q F v hCover hLocal
    _ ≤ (2*η)^4*(D*J/η^2)^2*H :=
      mul_le_mul_of_nonneg_left (hPoly Q hQ) (by positivity)
    _ = _ := by
      dsimp only [C,J]
      have he : (Real.sqrt (B*M₀))^2 = B*M₀ := Real.sq_sqrt (mul_nonneg hB hM₀)
      rw [show (D*(Real.sqrt (B*M₀)*A*(η^ω/η^2))/η^2)^2 =
        (Real.sqrt (B*M₀))^2*(D^2*A^2*(η^ω/η^2)^2/η^4) by ring,he]
      field_simp [hη.ne']
      <;> ring

end FixedMass
