import FixedMass.RareRoughProfileMorreyBound
import FixedMass.RareRoughProfileRates
import FixedMass.RareHeatRate

/-! The local square bound and the exterior tail yield a polynomial
times the Morrey power in the heat-band estimate. -/

open Filter Function MeasureTheory Metric PAM4D Set
open scoped BigOperators ENNReal FixedMass Topology

noncomputable section
namespace FixedMass

set_option maxHeartbeats 2600000 in
theorem exists_rareRoughProfile_geometric_product_bound
    (η : ℕ → ℝ) (hη : ∀ j, 0 < η j) (hη₁ : ∀ j, η j ≤ 1)
    {P q c α ω M Cpoly Ctail : ℝ} (hP : 0 < P) (hq : 0 < q) (hq₁ : q < 1)
    (hScale : ∀ j, P*q^j ≤ η j) (hc : 0 < c) (hα : α < 1)
    (hω : 0 ≤ ω) (hω' : ω ≤ 1) (hM : 0 ≤ M) (hCpoly : 0 ≤ Cpoly) (hCtail : 0 ≤ Ctail)
    (T : ℕ → Coordinates 4 → Coordinates 4 → ℂ) (u : EuclideanRealL2) (v : ℕ → EuclideanRealL2)
    (hT : ∀ j x, Measurable (T j x))
    (hMor : ∀ (x : Coordinates 4) {d : ℝ}, 0 < d →
      (∫ y in closedBall x d, u y ^ (2:ℕ)) ≤ M*d^(2*ω))
    (hApply : ∀ j, ∀ᵐ x ∂(volume : Measure (Coordinates 4)),
      v j x = (∫ y,T j x y*(rareEuclideanHeatFn ((1-α)*(η j)^2) u y:ℂ)).re)
    (hEnvelope : ∀ j, ∃ K : ℝ, 0 ≤ K ∧
      ∀ x y, (η j)^6*(1+dist x y/η j)^16*‖T j x y‖ ≤ K)
    (hPoly : ∀ (j : ℕ), ∀ Q : Finset (Fin 4 → ℤ),
      let R := ((j:ℝ)+1)^2+η j
      let F x y := (η j)^6*(1+dist x y/η j)^16*‖T j x y‖
      (∀ i ∈ Q, ‖rareRoughLatticePoint (η j) i‖ ≤ R) →
      (∑ i ∈ Q, (rareRoughCellLimitSupremum (η j) F (rareRoughLatticePoint (η j) i))^2) ≤
        Cpoly*(physicalRoughPolyLog (η j) R)^4)
    (hTail : ∀ (j : ℕ),
      (∫ x in (closedBall (0:Coordinates 4) (((j:ℝ)+1)^2))ᶜ, (v j x)^2) ≤
        (Ctail*Real.exp (-(c*((j:ℝ)+1)^2))/(η j)^2)^2) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ j, ‖v j‖ ≤ B*((j:ℝ)+1)^4*((η j)^ω/(η j)^2) := by
  obtain ⟨C,hC,hLocal⟩ := exists_rareRoughProfile_local_morrey_product_bound hα hω hω'
  let K := 5+|Real.log P|+|Real.log q|
  let L := Real.exp ((ω*Real.log q)^2/(4*c))/P^ω
  let A := Real.sqrt (C*M*Cpoly)*K^2
  let D := Ctail*L
  have hK : 0 ≤ K := by dsimp only [K]; positivity
  have hL : 0 ≤ L := by dsimp only [L]; positivity
  have hA : 0 ≤ A := by dsimp only [A]; positivity
  have hD : 0 ≤ D := mul_nonneg hCtail hL
  refine ⟨A+D,add_nonneg hA hD,?_⟩
  intro j
  let J := (j:ℝ)+1
  let E := closedBall (0:Coordinates 4) (J^2)
  let w := (η j)^ω/(η j)^2
  let b₁ := A*J^4*w
  let b₂ := D*w
  have hJ : 1 ≤ J := le_add_of_nonneg_left (Nat.cast_nonneg _)
  have hw : 0 ≤ w := div_nonneg (Real.rpow_nonneg (hη j).le _) (sq_nonneg _)
  have hb₁ : 0 ≤ b₁ := by dsimp only [b₁]; positivity
  have hb₂ : 0 ≤ b₂ := mul_nonneg hD hw
  obtain ⟨hLog₀,hLog⟩ := rareRoughProfile_window_log_le (hη j) (hη₁ j) hP hq hq₁.le j (hScale j)
  have hInner := hLocal (hη j) (sq_nonneg J) hM
    (mul_nonneg hCpoly (pow_nonneg hLog₀ 4)) (T j) u (v j) (hT j) hMor
    (hApply j) (hEnvelope j) (hPoly j)
  have hInner' : (∫ x in E,(v j x)^2) ≤ b₁^2 := by
    refine hInner.trans ((mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ hLog₀ hLog 4) hCpoly) (by positivity)).trans_eq ?_)
    change C*M*w^2*(Cpoly*(K*J^2)^4) = (A*J^4*w)^2
    have hA2 : A^2 = (C*M*Cpoly)*K^4 := by
      dsimp only [A]
      rw [mul_pow,Real.sq_sqrt (mul_nonneg (mul_nonneg hC hM) hCpoly)]
      ring
    rw [show (A*J^4*w)^2 = A^2*(J^4)^2*w^2 by ring,hA2]
    ring
  have hExp := rareRoughProfile_window_exp_le (hη j) hP hq hc hω j (hScale j)
  have hOuter' : (∫ x in Eᶜ,(v j x)^2) ≤ b₂^2 := by
    refine (hTail j).trans (pow_le_pow_left₀ (by positivity) ?_ 2)
    exact (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hExp hCtail) (sq_nonneg _)).trans_eq
      (by dsimp only [b₂,D,w]; ring)
  have hNorm : ‖v j‖ ≤ b₁+b₂ := by
    apply (sq_le_sq₀ (norm_nonneg _) (add_nonneg hb₁ hb₂)).mp
    rw [realL2_norm_sq_eq_integral,← integral_add_compl isClosed_closedBall.measurableSet
      (rareEuclideanL2_integrable_sq (v j))]
    exact (add_le_add hInner' hOuter').trans (by nlinarith only [mul_nonneg hb₁ hb₂])
  have hB₂ : b₂ ≤ D*J^4*w := mul_le_mul_of_nonneg_right
    (le_mul_of_one_le_right hD (one_le_pow₀ hJ)) hw
  exact hNorm.trans ((add_le_add_left hB₂ _).trans_eq (by dsimp only [b₁]; ring))

set_option maxHeartbeats 1400000 in
theorem exists_rareHeatRate_of_rough_product_norm
    (η : ℕ → ℝ) (hη : ∀ j, 0 < η j) (u : EuclideanRealL2) (v : ℕ → EuclideanRealL2)
    {P Q q α ω C D : ℝ} (hP : 0 < P) (hQ : 0 ≤ Q) (hq : 0 < q) (hq₁ : q < 1)
    (hLower : ∀ j, P*q^j ≤ η j) (hUpper : ∀ j, η j ≤ Q*q^j)
    (hMono : ∀ j, η (j+1) ≤ η j) (hα : 0 ≤ α) (hRatio : ∀ j, α*(η j)^2 ≤ (η (j+1))^2)
    (hω : 0 < ω) (hC : 0 ≤ C) (hD : 0 ≤ D)
    (hProduct : ∀ j, ‖v j‖ ≤ C*((j:ℝ)+1)^4*((η j)^ω/(η j)^2))
    (hBand : ∀ j, ‖rareEuclideanHeatAtTime (α*(η j)^2) u -
      rareEuclideanHeatAtTime ((1+α)*(η j)^2) u‖ ≤ (η j)^2*‖v j‖+D*(η j)^ω) :
    ∃ H : ℝ, 0 ≤ H ∧ ∀ t : ℝ, 0 < t → ‖rareEuclideanHeatAtTime t u-u‖ ≤ H*t^(ω/4) := by
  apply exists_rareHeatRate_of_geometric_bands u η hη hQ hP hq hq₁ hUpper hLower hMono
    hα hRatio hω (add_nonneg hC hD) 4
  intro j
  let J := (j:ℝ)+1
  have hJ : 1 ≤ J := le_add_of_nonneg_left (Nat.cast_nonneg _)
  have hEv : (η j)^2*(C*J^4*((η j)^ω/(η j)^2)) = C*J^4*(η j)^ω := by
    field_simp [(hη j).ne']
  have hD' : D*(η j)^ω ≤ D*J^4*(η j)^ω := mul_le_mul_of_nonneg_right
    (le_mul_of_one_le_right hD (one_le_pow₀ hJ)) (Real.rpow_nonneg (hη j).le _)
  exact (hBand j).trans ((add_le_add (((mul_le_mul_of_nonneg_left (hProduct j)
    (sq_nonneg _))).trans_eq hEv) hD').trans_eq (by ring))

end FixedMass
