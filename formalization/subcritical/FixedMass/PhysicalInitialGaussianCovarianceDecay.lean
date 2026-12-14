import FixedMass.MicroscopicGaussianMGF
import FixedMass.QuadraticTightnessNoiseHeat

/-! The covariance of two averaged microscopic heat tests decays
with their separation. -/

open Filter Function MeasureTheory PAM4D Set
open scoped ContinuousMap FixedMass InnerProductSpace

noncomputable section
namespace FixedMass

local instance physicalInitialGaussianCovarianceDecayUnitFact : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

private theorem realTorusL2_inner_eq_zero_of_disjoint_support {E F : Set UnitTorus}
    (hEF : Disjoint E F) (a b : RealTorusL2)
    (ha : ∀ᵐ z ∂(volume : Measure UnitTorus), z ∉ E → a z = 0)
    (hb : ∀ᵐ z ∂(volume : Measure UnitTorus), z ∉ F → b z = 0) : ⟪a,b⟫_ℝ = 0 := by
  rw [MeasureTheory.L2.inner_def,← integral_zero]
  apply integral_congr_ae
  filter_upwards [ha,hb] with z hza hzb
  by_cases hz : z ∈ E
  · rw [hzb (fun hf ↦ Set.disjoint_left.mp hEF hz hf),inner_zero_right]
  · rw [hza hz,inner_zero_left]

private theorem exp_neg_sq_div_le_exp_shift {a x : ℝ} (ha : 0 < a) :
    Real.exp (-(x^2)/a) ≤ Real.exp (a/4)*Real.exp (-x) := by
  rw [← Real.exp_add,Real.exp_le_exp,div_le_iff₀ ha]
  nlinarith only [sq_nonneg (x-a/2)]

set_option maxHeartbeats 3300000 in
theorem UnitTorusMollifier.exists_heatNoiseTest_inner_exp_bounds
    (φ : UnitTorusMollifier) {H : ℝ} (hH : 0 ≤ H) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {ε τ : ℝ} (hε : 0 < ε) (hτ : 0 < τ), τ ≤ 1 →
      ε*φ.radius ≤ H*Real.sqrt τ → ∀ (x y : Fin 2 → UnitTorus),
      let f (i : Fin 2) : RealTorusL2 := ∫ z, unitHeatNoiseTest hτ (x i) (y i) z • φ.test hε z
      ‖⟪f 0,f 1⟫_ℝ‖ ≤ C*τ⁻¹^6*Real.exp (-(dist (x 0) (x 1)/Real.sqrt τ)) ∧
      ∀ i, ‖⟪f 0,f 1⟫_ℝ‖ ≤ C*τ⁻¹^6*Real.exp (-(dist (x i) (y i)/Real.sqrt τ)) := by
  obtain ⟨A,hA,hHeat⟩ := exists_unitTorusHeat_gaussian_bound
  let K := 8*(1+H)
  let C := (3*A^3)*(Real.exp K+Real.exp 64+Real.exp 8)
  refine ⟨C,by dsimp only [C]; positivity,?_⟩
  intro ε τ hε hτ hτ₁ hReach x y f
  let R := Real.sqrt (A^3)*τ⁻¹^3
  have hR : 0 ≤ R := by dsimp only [R]; positivity
  have hs : 0 < Real.sqrt τ := Real.sqrt_pos.mpr hτ
  have hRsq : R^2 = A^3*τ⁻¹^6 := by
    dsimp only [R]
    rw [mul_pow,Real.sq_sqrt (pow_nonneg hA _)]
    ring
  have hCoeff {j a : ℝ} (hj : 0 ≤ j) (hj' : j ≤ 3) (ha : Real.exp a ≤ Real.exp K+Real.exp 64+Real.exp 8) :
      (j*R^2)*Real.exp a ≤ C*τ⁻¹^6 := by
    rw [hRsq,show j*(A^3*τ⁻¹^6)*Real.exp a = (j*A^3*Real.exp a)*τ⁻¹^6 by ring]
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul (mul_le_mul_of_nonneg_right hj' (pow_nonneg hA _)) ha (Real.exp_nonneg _) (by positivity))
      (pow_nonneg (inv_nonneg.mpr hτ.le) _)
  have hTest (i : Fin 2) : ‖f i‖ ≤ R*Real.exp (-(dist (x i) (y i)^2)/(32*τ)) :=
    (φ.norm_integral_smul_test_le hε _).trans
      (unitHeatNoiseTest_toLp_norm_le hA hτ (hHeat hτ hτ₁) (x i) (y i))
  have hFull (i : Fin 2) : ‖f i‖ ≤ R := (hTest i).trans (mul_le_of_le_one_right hR
    (Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _)) (by positivity))))
  let d (i : Fin 2) := dist (x i) (y i)/Real.sqrt τ
  let e := dist (x 0) (x 1)/Real.sqrt τ
  have hLin (i : Fin 2) : ‖f i‖ ≤ (R*Real.exp 8)*Real.exp (-d i) := by
    have hExp : -(dist (x i) (y i)^2)/(32*τ) = -((d i)^2)/32 := by
      dsimp only [d]
      rw [div_pow,Real.sq_sqrt hτ.le]
      ring
    exact ((hTest i).trans_eq (congrArg (fun q ↦ R*Real.exp q) hExp)).trans
      ((mul_le_mul_of_nonneg_left (exp_neg_sq_div_le_exp_shift (a := 32) (x := d i) (by norm_num)) hR).trans_eq
        (by norm_num; ring))
  have hInner := norm_inner_le_norm (𝕜 := ℝ) (f 0) (f 1)
  constructor
  · by_cases h : e ≤ K
    · have hExp : 1 ≤ Real.exp K*Real.exp (-e) := by
        rw [← Real.exp_add,← Real.exp_zero,Real.exp_le_exp]
        linarith
      have h := hCoeff (j := 1) (a := K) (by norm_num) (by norm_num)
        (by linarith only [Real.exp_nonneg 64,Real.exp_nonneg 8])
      calc
        ‖⟪f 0,f 1⟫_ℝ‖ ≤ R*R := hInner.trans (mul_le_mul (hFull 0) (hFull 1) (norm_nonneg _) hR)
        _ ≤ R^2*(Real.exp K*Real.exp (-e)) := (by ring : R*R = R^2*1).le.trans
          (mul_le_mul_of_nonneg_left hExp (sq_nonneg R))
        _ ≤ _ := by
          rw [← mul_assoc,← one_mul (R^2)]
          exact mul_le_mul_of_nonneg_right h (Real.exp_nonneg _)
    · have he : K < e := lt_of_not_ge h
      let N := e/4
      have hN : 0 ≤ N := div_nonneg (div_nonneg dist_nonneg hs.le) (by norm_num)
      let p (i : Fin 2) : RealTorusL2 := ∫ z, unitLocalizedHeatNoiseTest hτ (x i) (y i) N z • φ.test hε z
      let σ := (N+1)*Real.sqrt τ+ε*φ.radius
      have hStep : 8*(Real.sqrt τ+ε*φ.radius) < dist (x 0) (x 1) := by
        have hh := (lt_div_iff₀ hs).mp he
        dsimp only [K] at hh
        nlinarith only [hh,hReach]
      have hNs : N*Real.sqrt τ = dist (x 0) (x 1)/4 := by
        dsimp only [N,e]
        field_simp [hs.ne']
        <;> ring
      have hDis : Disjoint (Metric.closedBall (x 0) σ) (Metric.closedBall (x 1) σ) := by
        apply Metric.closedBall_disjoint_closedBall
        dsimp only [σ]
        rw [add_mul,one_mul,hNs]
        linarith only [hStep,show 0 ≤ dist (x 0) (x 1) from dist_nonneg]
      have hSupport (i : Fin 2) : ∀ᵐ z ∂(volume : Measure UnitTorus),
          z ∉ Metric.closedBall (x i) σ → p i z = 0 :=
        ae_localizedHeatNoiseTest_zero_outside_enlargedBall φ hε hτ (x i) (y i) N
      have hZero : ⟪p 0,p 1⟫_ℝ = 0 :=
        realTorusL2_inner_eq_zero_of_disjoint_support hDis (p 0) (p 1) (hSupport 0) (hSupport 1)
      have hErr (i : Fin 2) : ‖f i-p i‖ ≤ R*Real.exp (-(N^2)/16) := by
        let u := unitHeatNoiseTest hτ (x i) (y i)
        let v := unitLocalizedHeatNoiseTest hτ (x i) (y i) N
        have hU : Integrable (fun z ↦ u z • φ.test hε z) :=
          (u.continuous.smul (φ.continuous_test hε)).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
        have hV : Integrable (fun z ↦ v z • φ.test hε z) :=
          (v.continuous.smul (φ.continuous_test hε)).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
        have hEq : f i-p i = ∫ z, (u-v) z • φ.test hε z := by
          simpa only [ContinuousMap.sub_apply,sub_smul,Pi.sub_apply] using (integral_sub hU hV).symm
        rw [hEq]
        have hDiff := φ.norm_integral_smul_test_le hε (u-v)
        have hLoc := unitHeatNoiseTest_sub_localized_toLp_norm_le hA hτ (hHeat hτ hτ₁) (x i) (y i) hN
        exact hDiff.trans hLoc
      have hP (i : Fin 2) : ‖p i‖ ≤ 2*R := by
        have hErr' := (hErr i).trans (mul_le_of_le_one_right hR
          (Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _)) (by norm_num))))
        calc
          ‖p i‖ = ‖(p i-f i)+f i‖ := by rw [sub_add_cancel]
          _ ≤ ‖p i-f i‖+‖f i‖ := norm_add_le _ _
          _ ≤ 2*R := by rw [norm_sub_rev (p i) (f i)]; linarith only [hErr',hFull i]
      have hSplit : ⟪f 0,f 1⟫_ℝ = ⟪f 0-p 0,f 1⟫_ℝ+⟪p 0,f 1-p 1⟫_ℝ := by
        rw [inner_sub_left,inner_sub_right,hZero,sub_zero,sub_add_cancel]
      have hNexp : -(N^2)/16 = -(e^2)/256 := by dsimp only [N]; ring
      have hExp := exp_neg_sq_div_le_exp_shift (a := 256) (x := e) (by norm_num)
      have h := hCoeff (j := 3) (a := 64) (by norm_num) le_rfl
        (by linarith only [Real.exp_nonneg K,Real.exp_nonneg 8])
      have h₀ := (norm_inner_le_norm (𝕜 := ℝ) (f 0-p 0) (f 1)).trans
        (mul_le_mul (hErr 0) (hFull 1) (norm_nonneg _) (by positivity : 0 ≤ R*Real.exp (-(N^2)/16)))
      have h₁ := (norm_inner_le_norm (𝕜 := ℝ) (p 0) (f 1-p 1)).trans
        (mul_le_mul (hP 0) (hErr 1) (norm_nonneg _) (by positivity : 0 ≤ 2*R))
      rw [hSplit]
      refine (norm_add_le _ _).trans ((add_le_add h₀ h₁).trans ?_)
      rw [show R*Real.exp (-(N^2)/16)*R+2*R*(R*Real.exp (-(N^2)/16)) =
        (3*R^2)*Real.exp (-(N^2)/16) by ring,hNexp]
      refine (mul_le_mul_of_nonneg_left hExp (by positivity)).trans ?_
      rw [← mul_assoc,show (256:ℝ)/4 = 64 by norm_num]
      exact mul_le_mul_of_nonneg_right h (Real.exp_nonneg _)
  · intro i
    have h := hCoeff (j := 1) (a := 8) (by norm_num) (by norm_num)
      (by linarith only [Real.exp_nonneg K,Real.exp_nonneg 64])
    simp only [one_mul] at h
    have hh : ‖⟪f 0,f 1⟫_ℝ‖ ≤ (R^2*Real.exp 8)*Real.exp (-d i) := by
      fin_cases i
      · change ‖⟪f 0,f 1⟫_ℝ‖ ≤ _*Real.exp (-d 0)
        exact hInner.trans ((mul_le_mul (hLin 0) (hFull 1) (norm_nonneg _) (by positivity)).trans_eq (by ring))
      · change ‖⟪f 0,f 1⟫_ℝ‖ ≤ _*Real.exp (-d 1)
        exact hInner.trans ((mul_le_mul (hFull 0) (hLin 1) (norm_nonneg _) hR).trans_eq (by ring))
    exact hh.trans (mul_le_mul_of_nonneg_right h (Real.exp_nonneg _))

end FixedMass
