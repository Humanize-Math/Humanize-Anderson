import FixedMass.PhysicalNonlinearResidualTests
import FixedMass.PhysicalCoarsePolynomialWeight
import PAM4D.MixedDiagonalWeight

/-! Uniform polynomial envelopes for the residual heat tests, including
the zero-heat endpoint. The heat estimate is a moment at the test radius. -/

open Filter Function MeasureTheory PAM4D Set
open scoped BigOperators ENNReal FixedMass

noncomputable section
namespace FixedMass

local instance : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

private theorem coarsePolynomialWeight_heat_translate {r : ℝ} (hr : 0 < r) (x y : UnitTorus) :
    coarsePolynomialWeight r y ≤ (2:ℝ)^6 * coarsePolynomialWeight r x * uvScaledRelativeWeight r 12 (x-y) := by
  let a := ‖y‖/r
  let b := ‖x-y‖/r
  have ha : 0 ≤ a := by dsimp only [a]; positivity
  have hb : 0 ≤ b := by dsimp only [b]; positivity
  have hD : ‖x‖/r ≤ a+b := by
    have h := norm_add_le y (x-y)
    rw [add_sub_cancel] at h
    dsimp only [a,b]
    rw [← add_div]
    exact div_le_div_of_nonneg_right h hr.le
  have hSquare : (‖x‖/r)^2 ≤ (a+b)^2 :=
    pow_le_pow_left₀ (div_nonneg (norm_nonneg _) hr.le) hD 2
  have hBase : 1+(‖x‖/r)^2 ≤ (2*(1+b)^2)*(1+a^2) := by
    nlinarith only [hSquare,sq_nonneg (a-b),hb,mul_nonneg hb (sq_nonneg a),
      mul_nonneg (sq_nonneg a) (sq_nonneg b)]
  have hPow := pow_le_pow_left₀ (show 0 ≤ 1+(‖x‖/r)^2 by positivity) hBase 6
  have hInv : coarsePolynomialWeight r y ≤ (2*(1+b)^2)^6*coarsePolynomialWeight r x := by
    unfold coarsePolynomialWeight
    rw [← div_eq_mul_inv]
    apply (le_div_iff₀ (by positivity)).2
    rw [← div_eq_inv_mul]
    exact (div_le_iff₀ (by positivity)).2 (by simpa only [a,mul_pow] using hPow)
  refine hInv.trans_eq ?_
  unfold uvScaledRelativeWeight
  rw [dist_zero_right]
  change (2*(1+b)^2)^6*coarsePolynomialWeight r x = (2:ℝ)^6*coarsePolynomialWeight r x*(1+b)^12
  rw [mul_pow,← pow_mul]
  ring

set_option maxHeartbeats 1300000 in
theorem exists_unitCoarseResidualHeatTest_weighted_bound {D : ℝ} (hD : 0 ≤ D) :
    ∃ B : ℝ, 1 ≤ B ∧ ∀ {r t H : ℝ}, 0 < r → 0 ≤ t → t ≤ D*r^2 → 0 ≤ H →
      ∀ (f : C(UnitTorus, ℝ)), (∀ x, |f x| ≤ H*coarsePolynomialWeight r x) →
      ∀ x, |unitCoarseResidualHeatTest t f x| ≤ B*H*coarsePolynomialWeight r x := by
  obtain ⟨C,hC,hHeat⟩ := compactTorusHeat4_scaled_weighted 12
  let B := 1+2^6*C*(1+Real.sqrt D)^12
  have hB : 1 ≤ B := le_add_of_nonneg_right (by positivity)
  refine ⟨B,hB,?_⟩
  intro r t H hr ht₀ htD hH f hf x
  by_cases ht : 0 < t
  · rw [unitCoarseResidualHeatTest,dif_pos ht,coarseRealHeatConvolution_apply ht]
    let K (y : UnitTorus) := compactTorusHeat4 1 t (x-y)
    let w (y : UnitTorus) := uvScaledRelativeWeight r 12 y
    have hK : Continuous K := (uvCompactTorusHeat4_continuous ht).comp (continuous_const.sub continuous_id)
    have hK₀ (y : UnitTorus) : 0 ≤ K y := periodHeat4Real_nonneg _ _ _
    have hw : Continuous w := uvScaledRelativeWeight_continuous r 12 1
    let M := (2:ℝ)^6*H*coarsePolynomialWeight r x
    have hM : 0 ≤ M := mul_nonneg (by positivity) (coarsePolynomialWeight_nonneg x)
    have hIntA : Integrable (fun y ↦ K y*|f y|) :=
      (hK.mul f.continuous.abs).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    have hIntB : Integrable (fun y ↦ M*(w (x-y)*K y)) :=
      (continuous_const.mul ((hw.comp (continuous_const.sub continuous_id)).mul hK)).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
    have hPoint (y : UnitTorus) : K y*|f y| ≤ M*(w (x-y)*K y) := by
      have h := mul_le_mul_of_nonneg_left (coarsePolynomialWeight_heat_translate hr x y) hH
      exact (mul_le_mul_of_nonneg_left ((hf y).trans h) (hK₀ y)).trans_eq (by dsimp only [M,w]; ring)
    let μ : Measure UnitTorus := volume
    haveI : μ.IsNegInvariant := ⟨by
      rw [show μ = volume from rfl,volume_pi]
      exact (measurePreserving_pi (fun _ : Fin 4 ↦ (volume : Measure (AddCircle (1:ℝ))))
        (fun _ : Fin 4 ↦ (volume : Measure (AddCircle (1:ℝ))))
        (fun _ ↦ Measure.measurePreserving_neg (volume : Measure (AddCircle (1:ℝ))))).map_eq⟩
    have hTs : Real.sqrt t/r ≤ Real.sqrt D := by
      apply (div_le_iff₀ hr).2
      have h := Real.sqrt_le_sqrt htD
      rw [Real.sqrt_mul hD,Real.sqrt_sq_eq_abs,abs_of_pos hr,mul_comm (Real.sqrt D)] at h
      simpa only [mul_comm] using h
    have hBound : (∫ y : UnitTorus, w (x-y)*K y) ≤ C*(1+Real.sqrt D)^12 := by
      change (∫ y : UnitTorus, w (x-y)*compactTorusHeat4 1 t (x-y) ∂μ) ≤ _
      rw [integral_sub_left_eq_self (fun y ↦ w y*compactTorusHeat4 1 t y) μ x]
      exact (hHeat hr ht).trans (mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (by positivity) (add_le_add_left hTs 1) 12) hC)
    change |∫ y, K y*f y| ≤ _
    calc
      _ ≤ ∫ y, |K y*f y| := abs_integral_le_integral_abs
      _ = ∫ y, K y*|f y| := integral_congr_ae (ae_of_all _ fun y ↦ by simp only [abs_mul,abs_of_nonneg (hK₀ y)])
      _ ≤ ∫ y, M*(w (x-y)*K y) := integral_mono hIntA hIntB hPoint
      _ = M*(∫ y, w (x-y)*K y) := integral_const_mul _ _
      _ ≤ M*(C*(1+Real.sqrt D)^12) := mul_le_mul_of_nonneg_left hBound hM
      _ ≤ B*H*coarsePolynomialWeight r x := by
        dsimp only [M,B]
        have hW := coarsePolynomialWeight_nonneg (r := r) x
        nlinarith only [mul_nonneg hH hW]
  · rw [unitCoarseResidualHeatTest,dif_neg ht]
    exact (hf x).trans ((le_mul_of_one_le_left
      (mul_nonneg hH (coarsePolynomialWeight_nonneg x)) hB).trans_eq (by ring))

set_option maxHeartbeats 850000 in
theorem exists_physicalResidualTensorTest_weighted_bound {D : ℝ} (hD : 0 ≤ D) :
    ∃ B : ℝ, 1 ≤ B ∧ ∀ {I : Type*} [Fintype I] {r v : ℝ}, 0 < r →
      ∀ (a A E : I → ℝ) (f k : I → C(UnitTorus, ℝ)) (s t : I → ℝ),
      (∀ i, 0 ≤ A i) → (∀ i, 0 ≤ E i) →
      (∀ i x, |f i x| ≤ (A i/r)*coarsePolynomialWeight r x) →
      (∀ i y, |k i y| ≤ (E i/r)*coarsePolynomialWeight r y) →
      (∀ i, s i-v ∈ Icc 0 (D*r^2)) → (∀ i, t i-v ∈ Icc 0 (D*r^2)) →
      ∀ x y, ‖physicalResidualTensorTest a f k s t v (x,y)‖ ≤
        (B*(∑ i, |a i| *A i*E i)/r^2)*coarsePolynomialWeight r x := by
  obtain ⟨B,hB,hHeat⟩ := exists_unitCoarseResidualHeatTest_weighted_bound hD
  have hB₀ : 0 ≤ B := zero_le_one.trans hB
  refine ⟨B^2,one_le_pow₀ hB,?_⟩
  intro I _ r v hr a A E f k s t hA hE hf hk hs ht x y
  let F (i : I) := unitCoarseResidualHeatTest (s i-v) (f i) x
  let K (i : I) := unitCoarseResidualHeatTest (t i-v) (k i) y
  have hF (i : I) : |F i| ≤ B*(A i/r)*coarsePolynomialWeight r x :=
    hHeat hr (hs i).1 (hs i).2 (div_nonneg (hA i) hr.le) (f i) (hf i) x
  have hK (i : I) : |K i| ≤ B*(E i/r) := by
    refine (hHeat hr (ht i).1 (ht i).2 (div_nonneg (hE i) hr.le) (k i) (hk i) y).trans ?_
    exact mul_le_of_le_one_right (mul_nonneg hB₀ (div_nonneg (hE i) hr.le)) (coarsePolynomialWeight_le_one y)
  change |∑ i, a i*F i*K i| ≤ _
  calc
    _ ≤ ∑ i, |a i*F i*K i| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ i, ((B^2* (|a i| *A i*E i))/r^2)*coarsePolynomialWeight r x := by
      apply Finset.sum_le_sum
      intro i _
      rw [abs_mul,abs_mul]
      refine (mul_le_mul (mul_le_mul_of_nonneg_left (hF i) (abs_nonneg _)) (hK i) (abs_nonneg _)
        (mul_nonneg (abs_nonneg _) (mul_nonneg (mul_nonneg hB₀ (div_nonneg (hA i) hr.le))
          (coarsePolynomialWeight_nonneg x)))).trans_eq ?_
      field_simp [hr.ne']
      ring
    _ = _ := by simp_rw [← Finset.sum_mul,← Finset.sum_div,← Finset.mul_sum]

end FixedMass
