import FixedMass.ScreeningCorrectionGridDecay

/-! The lattice summation costs four powers of inverse length. -/

open Filter Function MeasureTheory PAM4D Set
open scoped BigOperators ComplexConjugate ENNReal InnerProductSpace Topology FixedMass

noncomputable section
namespace FixedMass

local instance : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

set_option maxHeartbeats 600000

theorem exists_gaussian_frequency_tsum_bound {K : ℝ} (hK : 0 < K) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ {r : ℝ}, 0 < r → r ≤ 1 →
      let g (k : Grid 4) := Real.exp (-K * (r ^ 2 * squareSum (periodicFrequency 1 k)))
      Summable g ∧ ∑' k, g k ≤ B / r ^ 4 := by
  let a := (16 * Real.pi ^ 2 * K)⁻¹
  have ha : 0 < a := by dsimp only [a]; positivity
  obtain ⟨C,hC,hHeat⟩ := periodHeat4Real_uniform
  refine ⟨C * (4 * Real.pi) ^ 2 * (1 + a ^ 2),by positivity,?_⟩
  intro r hr hr₁
  let t := a / r ^ 2
  have ht : 0 < t := by dsimp only [t]; positivity
  let G (k : Grid 4) := euclideanHeat4 t (gridPoint 1 k)
  have hFin : (∑' k, ENNReal.ofReal (G k)) < ⊤ := by
    have h := periodHeat4_finite zero_lt_one ht (0 : Coordinates 4)
    change (∑' k : Grid 4, ENNReal.ofReal (euclideanHeat4 t (0 + gridPoint 1 k))) < ⊤ at h
    simpa only [G, zero_add] using h
  have hG₀ (k : Grid 4) : 0 ≤ G k := euclideanHeat4_nonneg _ _
  have hSum : Summable G := by
    simpa only [ENNReal.toReal_ofReal (hG₀ _)] using ENNReal.summable_toReal hFin.ne
  have hG : ∑' k, G k = periodHeat4Real 1 t 0 := by
    change (∑' k, G k) = (∑' k : Grid 4, ENNReal.ofReal (euclideanHeat4 t (0 + gridPoint 1 k))).toReal
    simp only [zero_add]
    change (∑' k, G k) = (∑' k, ENNReal.ofReal (G k)).toReal
    calc
      _ = ∑' k, (ENNReal.ofReal (G k)).toReal := tsum_congr fun k => (ENNReal.toReal_ofReal (hG₀ k)).symm
      _ = _ := (ENNReal.tsum_toReal_eq (fun _ : Grid 4 => ENNReal.ofReal_ne_top)).symm
  let c := (4 * Real.pi * t) ^ 2
  have hc : 0 < c := by dsimp only [c]; positivity
  have hFormula (k : Grid 4) : Real.exp (-K * (r ^ 2 * squareSum (periodicFrequency 1 k))) = c * G k := by
    have hFreq : periodicFrequency 1 k = (2 * Real.pi) • gridPoint 1 k := by
      funext i
      simp [periodicFrequency, gridPoint, Pi.smul_apply]
    rw [hFreq, squareSum_smul, show -K * (r ^ 2 * ((2 * Real.pi) ^ 2 * squareSum (gridPoint 1 k))) =
      -squareSum (gridPoint 1 k) / (4 * t) by
      dsimp only [t,a]
      field_simp [Real.pi_ne_zero,hK.ne',hr.ne']
      ring]
    change Real.exp _ = c * (c⁻¹ * Real.exp _)
    rw [← mul_assoc, mul_inv_cancel₀ hc.ne', one_mul]
  dsimp only
  simp_rw [hFormula]
  refine ⟨hSum.mul_left c,?_⟩
  rw [tsum_mul_left, hG]
  calc
    _ ≤ c * (C * (t⁻¹ ^ 2 + 1⁻¹ ^ 4)) := mul_le_mul_of_nonneg_left (hHeat zero_lt_one ht 0) hc.le
    _ = C * (4 * Real.pi) ^ 2 * (1 + t ^ 2) := by
      dsimp only [c]
      simp only [inv_one, one_pow]
      field_simp [ht.ne']
      ring
    _ ≤ C * (4 * Real.pi) ^ 2 * ((1 + a ^ 2) / r ^ 4) := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      have h₄ : r ^ 4 ≤ 1 := pow_le_one₀ hr.le hr₁
      dsimp only [t]
      rw [div_pow, ← pow_mul]
      apply (le_div_iff₀ (pow_pos hr 4)).2
      rw [add_mul, one_mul, div_mul_cancel₀ _ (pow_ne_zero _ hr.ne')]
      exact add_le_add_right h₄ _
    _ = _ := by ring

theorem exists_tsum_norm_correctionGridDifference_le {m : ℝ} (hm : 0 < m) (n : ℕ) (hn : n ≤ 16) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ {r : ℝ}, 0 < r → r ≤ 1 → 2 * Real.pi * r ≤ 1 → ∀ i : Fin 4,
      let a (k : Grid 4) := (correctionSymbol (r ^ 2) (massiveFrequency m k) : ℂ)
      Summable (fun k => ‖correctionGridDifference i a n k‖) ∧
        (∑' k, ‖correctionGridDifference i a n k‖) ≤ B * r ^ n / r ^ 6 := by
  obtain ⟨A,K,hA,hK,hD⟩ := exists_norm_correctionGridDifference_le_gaussian hm n hn
  obtain ⟨C,hC,hGauss⟩ := exists_gaussian_frequency_tsum_bound hK
  refine ⟨A * C,by positivity,?_⟩
  intro r hr hr₁ hStep i
  let f (k : Grid 4) := ‖correctionGridDifference i (fun k => (correctionSymbol (r ^ 2) (massiveFrequency m k) : ℂ)) n k‖
  let g (k : Grid 4) := Real.exp (-K * (r ^ 2 * squareSum (periodicFrequency 1 k)))
  let D := A * r ^ n / r ^ 2
  have hD₀ : 0 ≤ D := by dsimp only [D]; positivity
  have ⟨hG,hGB⟩ := hGauss hr hr₁
  have hFG (k : Grid 4) : f k ≤ D * g k := hD hr hr₁ hStep i k
  have hF : Summable f := Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hFG (hG.mul_left D)
  refine ⟨hF,?_⟩
  change ∑' k, f k ≤ A * C * r ^ n / r ^ 6
  calc
    _ ≤ ∑' k, D * g k := hF.tsum_le_tsum hFG (hG.mul_left D)
    _ ≤ D * (C / r ^ 4) := by rw [tsum_mul_left]; exact mul_le_mul_of_nonneg_left hGB hD₀
    _ = _ := by dsimp only [D]; field_simp [hr.ne']; ring

private theorem exists_tsum_periodLiftDecay_frequency_bound :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ {r : ℝ}, 0 < r → r ≤ 1 →
      let a (k : Grid 4) := periodLiftDecay 3 (r • periodicFrequency 1 k)
      Summable a ∧ ∑' k, a k ≤ B / r ^ 4 := by
  obtain ⟨C,hC,hRow⟩ := normalized_period_inverseBracketPow (n := 4) (d := 3) (by norm_num)
  refine ⟨C.toReal,ENNReal.toReal_nonneg,?_⟩
  intro r hr hr₁
  let a (k : Grid 4) := periodLiftDecay 3 (r • periodicFrequency 1 k)
  have hA (k : Grid 4) : 0 ≤ a k := periodLiftDecay_nonneg _
  have hFreq (k : Grid 4) : gridPoint (2 * Real.pi / r⁻¹) k = r • periodicFrequency 1 k := by
    funext j
    simp only [periodicFrequency, gridPoint, div_one, div_inv_eq_mul, Pi.smul_apply, smul_eq_mul]
    ring
  have hRow' := hRow r⁻¹ ((one_le_inv₀ hr).2 hr₁) 0
  simp only [inv_inv, sub_zero, hFreq, inverseBracketPow] at hRow'
  change ENNReal.ofReal (r ^ 4) * (∑' k, ENNReal.ofReal (a k)) ≤ C at hRow'
  have hNotTop : (∑' k, ENNReal.ofReal (a k)) ≠ ⊤ := by
    intro hTop
    rw [hTop, ENNReal.mul_top (ENNReal.ofReal_pos.mpr (pow_pos hr _)).ne'] at hRow'
    exact hC.ne (top_le_iff.mp hRow')
  have hEach (k : Grid 4) : (ENNReal.ofReal (a k)).toReal = a k := ENNReal.toReal_ofReal (hA k)
  have hSum : Summable a := by simpa only [hEach] using ENNReal.summable_toReal hNotTop
  have hToReal : (∑' k, ENNReal.ofReal (a k)).toReal = ∑' k, a k :=
    (ENNReal.tsum_toReal_eq (fun _ => ENNReal.ofReal_ne_top)).trans (tsum_congr hEach)
  refine ⟨hSum,(le_div_iff₀ (pow_pos hr _)).2 ?_⟩
  have h := ENNReal.toReal_mono hC.ne hRow'
  rwa [ENNReal.toReal_mul, hToReal, ENNReal.toReal_ofReal (pow_nonneg hr.le _), mul_comm] at h

theorem exists_tsum_norm_correctionGridDifference_le_high {m : ℝ} (hm : 0 < m) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ {r : ℝ}, 0 < r → r ≤ 1 → 2 * Real.pi * r ≤ 1 → ∀ (i : Fin 4) (n : ℕ),
      let a (k : Grid 4) := (correctionSymbol (r ^ 2) (massiveFrequency m k) : ℂ)
      Summable (fun k => ‖correctionGridDifference i a n k‖) ∧
        (∑' k, ‖correctionGridDifference i a n k‖) ≤
          (B / r ^ 6) * (correctionDifferenceConstant * (n + 1 : ℝ) * r) ^ n := by
  obtain ⟨A,hA,hD⟩ := exists_norm_correctionGridDifference_le_high hm
  obtain ⟨C,hC,hDecay⟩ := exists_tsum_periodLiftDecay_frequency_bound
  refine ⟨A * C,by positivity,?_⟩
  intro r hr hr₁ hStep i n
  let f (k : Grid 4) := ‖correctionGridDifference i (fun k => (correctionSymbol (r ^ 2) (massiveFrequency m k) : ℂ)) n k‖
  let g (k : Grid 4) := periodLiftDecay 3 (r • periodicFrequency 1 k)
  let D := (A / r ^ 2) * (correctionDifferenceConstant * (n + 1 : ℝ) * r) ^ n
  have hD₀ : 0 ≤ D := by
    have := correctionDifferenceConstant_pos
    dsimp only [D]
    positivity
  have ⟨hG,hGB⟩ := hDecay hr hr₁
  have hFG (k : Grid 4) : f k ≤ D * g k := hD hr hr₁ hStep i n k
  have hF : Summable f := Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hFG (hG.mul_left D)
  refine ⟨hF,?_⟩
  change ∑' k, f k ≤ (A * C / r ^ 6) * (correctionDifferenceConstant * (n + 1 : ℝ) * r) ^ n
  calc
    _ ≤ ∑' k, D * g k := hF.tsum_le_tsum hFG (hG.mul_left D)
    _ ≤ D * (C / r ^ 4) := by rw [tsum_mul_left]; exact mul_le_mul_of_nonneg_left hGB hD₀
    _ = _ := by dsimp only [D]; field_simp [hr.ne']; ring

end FixedMass
