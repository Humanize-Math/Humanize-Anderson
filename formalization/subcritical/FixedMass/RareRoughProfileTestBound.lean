import FixedMass.RareRoughProfileHeatRate

open Filter Function MeasureTheory Metric PAM4D Set
open scoped ENNReal FixedMass Topology

noncomputable section
namespace FixedMass

set_option maxHeartbeats 3200000 in
theorem exists_rareRoughProfile_polynomial_test_bound
    (η : ℕ → ℝ) (hη : ∀ j, 0 < η j) (hη₁ : ∀ j, η j ≤ 1) {P q c M Cpoly Ctail : ℝ}
    (hP : 0 < P) (hq : 0 < q) (hq₁ : q < 1) (hScale : ∀ j, P*q^j ≤ η j)
    (hc : 0 < c) (hM : 0 ≤ M) (hCpoly : 0 ≤ Cpoly) (hCtail : 0 ≤ Ctail)
    (T : ℕ → Coordinates 4 → Coordinates 4 → ℂ) (k : Coordinates 4 → ℝ) (v : ℕ → EuclideanRealL2)
    (hT : ∀ j x, Measurable (T j x)) (hK : Measurable k) (hKb : ∀ x, ‖k x‖ ≤ M)
    (hApply : ∀ j, ∀ᵐ x ∂(volume : Measure (Coordinates 4)), v j x = (∫ y,T j x y*(k y:ℂ)).re)
    (hEnvelope : ∀ j, ∃ K : ℝ, 0 ≤ K ∧ ∀ x y, (η j)^6*(1+dist x y/η j)^16*‖T j x y‖ ≤ K)
    (hPoly : ∀ (j : ℕ), ∀ Q : Finset (Fin 4 → ℤ),
      let R := ((j:ℝ)+1)^2+η j
      let F x y := (η j)^6*(1+dist x y/η j)^16*‖T j x y‖
      (∀ i ∈ Q, ‖rareRoughLatticePoint (η j) i‖ ≤ R) →
        (∑ i ∈ Q, (rareRoughCellLimitSupremum (η j) F (rareRoughLatticePoint (η j) i))^2) ≤
          Cpoly*(physicalRoughPolyLog (η j) R)^4)
    (hTail : ∀ (j : ℕ), (∫ x in (closedBall (0:Coordinates 4) (((j:ℝ)+1)^2))ᶜ, (v j x)^2) ≤
      (Ctail*Real.exp (-(c*((j:ℝ)+1)^2))/(η j)^2)^2) :
    ∃ B ≥ 0, ∀ j, ‖v j‖ ≤ B*((j:ℝ)+1)^4 := by
  obtain ⟨D,hD,hPoint⟩ := exists_rareRoughProfile_cell_product_bound
  let K := 5+|Real.log P|+|Real.log q|
  let L := Real.exp ((2*Real.log q)^2/(4*c))/P^2
  let C := 16*(D*M)^2*Cpoly
  let A := Real.sqrt C*K^2
  let B := Ctail*L
  have hC : 0 ≤ C := by dsimp only [C]; positivity
  have hA : 0 ≤ A := by dsimp only [A]; positivity
  have hB : 0 ≤ B := by dsimp only [B,L]; positivity
  refine ⟨A+B,add_nonneg hA hB,?_⟩
  intro j
  let J := (j:ℝ)+1
  let E := closedBall (0:Coordinates 4) (J^2)
  let F (x y : Coordinates 4) := (η j)^6*(1+dist x y/η j)^16*‖T j x y‖
  have hJ : 1 ≤ J := le_add_of_nonneg_left (Nat.cast_nonneg _)
  have hJ₀ : 0 ≤ J := zero_le_one.trans hJ
  obtain ⟨Q,hQ,hCover⟩ := exists_rareRough_lattice_cover (hη j) (sq_nonneg J)
  obtain ⟨U,hU,hU'⟩ := hEnvelope j
  have hkMeas : Measurable (fun y ↦ (k y:ℂ)) := Complex.continuous_ofReal.measurable.comp hK
  have hLocal (i : Fin 4 → ℤ) (hi : i ∈ Q) :
      ∀ᵐ x ∂(volume : Measure (Coordinates 4)), x ∈ closedBall (rareRoughLatticePoint (η j) i) (η j) →
        ‖v j x‖ ≤ (D*M/(η j)^2)*rareRoughCellLimitSupremum (η j) F (rareRoughLatticePoint (η j) i) := by
    filter_upwards [hApply j] with x hx hx'
    rw [hx,Real.norm_eq_abs]
    exact (Complex.abs_re_le_norm _).trans (hPoint (hη j) (T j) (fun y ↦ (k y:ℂ))
      (fun x ↦ (hT j x).mul hkMeas) hU hM (fun x ↦ by rw [Complex.norm_real]; exact hKb x) hU' i x hx')
  have hIn : (∫ x in E,(v j x)^2) ≤ (A*J^4)^2 := by
    have hh := rareRough_integral_sq_le_sum_cells (hη j) (sq_nonneg J)
      (div_nonneg (mul_nonneg hD hM) (sq_nonneg _)) Q F (v j) hCover hLocal
    have hPoly' := hPoly j Q hQ
    obtain ⟨hLog₀,hLog⟩ := rareRoughProfile_window_log_le (hη j) (hη₁ j) hP hq hq₁.le j (hScale j)
    refine hh.trans ((mul_le_mul_of_nonneg_left hPoly' (by positivity)).trans ?_)
    have he : (2*η j)^4*(D*M/(η j)^2)^2 = 16*(D*M)^2 := by field_simp [(hη j).ne']; ring
    rw [he,← mul_assoc]
    change C*(physicalRoughPolyLog (η j) (J^2+η j))^4 ≤ (A*J^4)^2
    refine (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hLog₀ hLog 4) hC).trans_eq ?_
    change C*(K*J^2)^4 = (A*J^4)^2
    rw [show (A*J^4)^2 = (Real.sqrt C)^2*(K*J^2)^4 by dsimp only [A]; ring,
      Real.sq_sqrt hC]
  have hOut : (∫ x in Eᶜ,(v j x)^2) ≤ B^2 := by
    have hh := rareRoughProfile_window_exp_le (hη j) hP hq hc (by norm_num : (0:ℝ) ≤ 2) j (hScale j)
    rw [Real.rpow_two,Real.rpow_two] at hh
    refine (hTail j).trans (pow_le_pow_left₀ (by positivity) ?_ 2)
    exact (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hh hCtail) (sq_nonneg _)).trans_eq
      (by dsimp only [B,L]; field_simp [(hη j).ne']; ring)
  have hN : ‖v j‖ ≤ A*J^4+B := by
    apply (sq_le_sq₀ (norm_nonneg _) (add_nonneg (mul_nonneg hA (pow_nonneg hJ₀ _)) hB)).mp
    rw [← rareL2_integral_sq,← integral_add_compl isClosed_closedBall.measurableSet
      (rareEuclideanL2_integrable_sq (v j))]
    exact (add_le_add hIn hOut).trans (by nlinarith only [mul_nonneg (mul_nonneg hA (pow_nonneg hJ₀ 4)) hB])
  have hBJ : B ≤ B*J^4 := le_mul_of_one_le_right hB (one_le_pow₀ hJ)
  exact hN.trans ((add_le_add_left hBJ _).trans_eq (by rw [add_mul]))

end FixedMass
