import Critical.DecayDifferences
import FixedMass.ScreeningCorrectionLatticeBounds

/-! Tensor version of the lattice summation step in FixedMass.ScreeningCorrectionLatticeBounds. -/
noncomputable section
namespace Critical.Decay.MatrixLine
open FixedMass PAM4D MeasureTheory Modes
open scoped FixedMass ComplexConjugate InnerProductSpace ENNReal ContinuousMap Topology
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 650000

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

theorem lattice :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ {G : KineticMatrix}, matrixCube G (1/8) → ∀ {r : ℝ}, 0 < r → r ≤ 1 → 2 * Real.pi * r ≤ 1 → ∀ (i : Fin 4) (n : ℕ),
      let a (k : Grid 4) := (correctionSymbol (r ^ 2) (matrixSymbol G k) : ℂ)
      Summable (fun k => ‖correctionGridDifference i a n k‖) ∧
        (∑' k, ‖correctionGridDifference i a n k‖) ≤
          (B / r ^ 6) * (correctionDifferenceConstant * (n + 1 : ℝ) * r) ^ n := by
  obtain ⟨A,hA,hD⟩ := grid_bound
  obtain ⟨C,hC,hDecay⟩ := exists_tsum_periodLiftDecay_frequency_bound
  refine ⟨A * C,by positivity,?_⟩
  intro G hg r hr hr₁ hStep i n
  let f (k : Grid 4) := ‖correctionGridDifference i (fun k => (correctionSymbol (r ^ 2) (matrixSymbol G k) : ℂ)) n k‖
  let g (k : Grid 4) := periodLiftDecay 3 (r • periodicFrequency 1 k)
  let D := (A / r ^ 2) * (correctionDifferenceConstant * (n + 1 : ℝ) * r) ^ n
  have hD₀ : 0 ≤ D := by
    have := correctionDifferenceConstant_pos
    dsimp only [D]
    positivity
  have ⟨hG,hGB⟩ := hDecay hr hr₁
  have hFG (k : Grid 4) : f k ≤ D * g k := hD hg hr hr₁ hStep i n k
  have hF : Summable f := Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hFG (hG.mul_left D)
  refine ⟨hF,?_⟩
  change ∑' k, f k ≤ (A * C / r ^ 6) * (correctionDifferenceConstant * (n + 1 : ℝ) * r) ^ n
  calc
    _ ≤ ∑' k, D * g k := hF.tsum_le_tsum hFG (hG.mul_left D)
    _ ≤ D * (C / r ^ 4) := by rw [tsum_mul_left]; exact mul_le_mul_of_nonneg_left hGB hD₀
    _ = _ := by dsimp only [D]; field_simp [hr.ne']; ring

end Critical.Decay.MatrixLine

