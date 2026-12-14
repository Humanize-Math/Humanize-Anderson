import FixedMass.TerminalScreenRemoval
import PAM4D.TorusHeatMultiplier

/-! Bounded Fourier multipliers for removing the free correction.
The inverse smoothing appears only in the combined bounded symbol. -/

open PAM4D

noncomputable section
namespace FixedMass

local instance : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

private theorem sqrt_kb_eq {τ x : ℝ} (hτ : 0 < τ) (hx : 0 < x) :
    cutoffGreenSymbol τ x * Real.sqrt (correctionSymbol τ x) =
      Real.sqrt (cutoffGreenSymbol τ x) * Real.exp (-(τ * x) / 2) := by
  have hK := (cutoffGreenSymbol_pos hτ hx).le
  have hL := (correctionSymbol_pos hτ hx).le
  have hs : (cutoffGreenSymbol τ x * Real.sqrt (correctionSymbol τ x)) ^ 2 =
      (Real.sqrt (cutoffGreenSymbol τ x) * Real.exp (-(τ * x) / 2)) ^ 2 := by
    rw [mul_pow, mul_pow, Real.sq_sqrt hL, Real.sq_sqrt hK, ← Real.exp_nat_mul]
    norm_num only [Nat.cast_ofNat]
    rw [show (2 : ℝ) * (-(τ * x) / 2) = -τ * x by ring]
    rw [pow_two, mul_assoc, cutoffGreenSymbol_mul_correctionSymbol hτ hx, freeHeatSymbol]
  exact (sq_eq_sq₀ (mul_nonneg hK (Real.sqrt_nonneg _))
    (mul_nonneg (Real.sqrt_nonneg _) (Real.exp_pos _).le)).mp hs

private def realFourierMultiplier (a : Grid 4 → ℝ) {C : ℝ} (hC : 0 ≤ C)
    (h : ∀ k, |a k| ≤ C) : UnitTorusOperator :=
  torusFourierMultiplier (L := 1) (fun k ↦ (a k : ℂ)) hC
    (fun k ↦ by simpa only [Complex.norm_real, Real.norm_eq_abs] using h k)

private theorem realFourierMultiplier_repr (a : Grid 4 → ℝ) {C : ℝ} (hC : 0 ≤ C)
    (h : ∀ k, |a k| ≤ C) (f : UnitTorusL2) (k : Grid 4) :
    (torusOperatorFourierBasis 1).repr (realFourierMultiplier a hC h f) k =
      (a k : ℂ) * (torusOperatorFourierBasis 1).repr f k :=
  torusFourierMultiplier_repr _ _ _ _ _

private theorem norm_realFourierMultiplier_le (a : Grid 4 → ℝ) {C : ℝ} (hC : 0 ≤ C)
    (h : ∀ k, |a k| ≤ C) : ‖realFourierMultiplier a hC h‖ ≤ C :=
  torusFourierMultiplier_norm_le _ _ _

def correctionRoot (m τ : ℝ) (hm : 0 < m) (hτ : 0 < τ) : UnitTorusOperator :=
  realFourierMultiplier (fun k ↦ Real.sqrt (correctionSymbol τ (massiveFrequency m k)))
    (Real.sqrt_nonneg τ⁻¹) (fun k ↦ by
      rw [abs_of_nonneg (Real.sqrt_nonneg _)]
      exact Real.sqrt_le_sqrt (correctionSymbol_le_inv_time hτ (massiveFrequency_pos hm k)))

theorem correctionRoot_norm_le {m τ : ℝ} (hm : 0 < m) (hτ : 0 < τ) :
    ‖correctionRoot m τ hm hτ‖ ≤ Real.sqrt τ⁻¹ := norm_realFourierMultiplier_le _ _ _

theorem correctionRoot_repr {m τ : ℝ} (hm : 0 < m) (hτ : 0 < τ)
    (f : UnitTorusL2) (k : Grid 4) :
    (torusOperatorFourierBasis 1).repr (correctionRoot m τ hm hτ f) k =
      (Real.sqrt (correctionSymbol τ (massiveFrequency m k)) : ℂ) *
        (torusOperatorFourierBasis 1).repr f k :=
  realFourierMultiplier_repr _ _ _ _ _

theorem correctionRoot_sq {m τ : ℝ} (hm : 0 < m) (hτ : 0 < τ) :
    correctionRoot m τ hm hτ * correctionRoot m τ hm hτ = freeCorrection m τ hm hτ := by
  ext f : 1
  apply (torusOperatorFourierBasis 1).repr.injective
  ext k
  rw [ContinuousLinearMap.mul_apply, correctionRoot_repr, correctionRoot_repr,
    freeCorrection_repr, ← mul_assoc, ← Complex.ofReal_mul, ← pow_two,
    Real.sq_sqrt (correctionSymbol_pos hτ (massiveFrequency_pos hm k)).le]

private def smoothingSymbol (α τ x : ℝ) : ℝ := Real.exp (-(α * τ * x))

def terminalSmoothing (α τ : ℝ) (hα : 0 ≤ α) (hτ : 0 < τ) : UnitTorusOperator :=
  realFourierMultiplier (fun k ↦ smoothingSymbol α τ (squareSum (periodicFrequency 1 k)))
    zero_le_one (fun k ↦ by
      change |Real.exp (-(α * τ * squareSum (periodicFrequency 1 k)))| ≤ 1
      rw [abs_of_nonneg (Real.exp_pos _).le]
      exact Real.exp_le_one_iff.mpr (neg_nonpos.mpr
        (mul_nonneg (mul_nonneg hα hτ.le) (squareSum_nonneg _))))

theorem terminalSmoothing_eq_torusFourierHeat {α τ : ℝ} (hα : 0 ≤ α) (hτ : 0 < τ) :
    terminalSmoothing α τ hα hτ = torusFourierHeat (L := 1) (α * τ) (mul_nonneg hα hτ.le) := by
  apply ContinuousLinearMap.ext
  intro f
  apply (torusOperatorFourierBasis 1).repr.injective
  ext k
  rw [torusFourierHeat_repr, terminalSmoothing, realFourierMultiplier_repr]
  simp only [smoothingSymbol, torusHeatSymbol, Complex.ofReal_exp, Complex.ofReal_neg]

private def smoothingCompensatedSymbol (α m τ x : ℝ) : ℝ :=
  Real.sqrt (cutoffGreenSymbol τ x) * Real.exp (-(1 / 2 - α) * τ * x - α * τ * m)

def terminalCompensated (α m τ : ℝ) (hα : 0 ≤ α) (hαmax : α ≤ 1 / 2)
    (hm : 0 < m) (hτ : 0 < τ) : UnitTorusOperator :=
  realFourierMultiplier (fun k ↦ smoothingCompensatedSymbol α m τ (massiveFrequency m k))
    (Real.sqrt_nonneg τ) (fun k ↦ by
      have hx := massiveFrequency_pos hm k
      change |Real.sqrt (cutoffGreenSymbol τ (massiveFrequency m k)) *
        Real.exp (-(1 / 2 - α) * τ * massiveFrequency m k - α * τ * m)| ≤ Real.sqrt τ
      rw [abs_of_nonneg (by positivity)]
      calc
        _ ≤ Real.sqrt (cutoffGreenSymbol τ (massiveFrequency m k)) * 1 := by
          apply mul_le_mul_of_nonneg_left (Real.exp_le_one_iff.mpr ?_) (Real.sqrt_nonneg _)
          simpa only [neg_mul] using sub_nonpos_of_le ((neg_nonpos.mpr
            (mul_nonneg (mul_nonneg (sub_nonneg.mpr hαmax) hτ.le) hx.le)).trans
              (mul_nonneg (mul_nonneg hα hτ.le) hm.le))
        _ ≤ _ := by
          rw [mul_one]
          exact Real.sqrt_le_sqrt (cutoffGreenSymbol_le_time hx))

theorem terminalCompensated_norm_le {α m τ : ℝ} (hα : 0 ≤ α) (hαmax : α ≤ 1 / 2)
    (hm : 0 < m) (hτ : 0 < τ) :
    ‖terminalCompensated α m τ hα hαmax hm hτ‖ ≤ Real.sqrt τ :=
  norm_realFourierMultiplier_le _ _ _

private theorem terminal_diagonal_symbols {α m τ : ℝ} (hm : 0 < m) (hτ : 0 < τ) (k : Grid 4) :
    let x := massiveFrequency m k
    smoothingSymbol α τ (squareSum (periodicFrequency 1 k)) * smoothingCompensatedSymbol α m τ x =
      cutoffGreenSymbol τ x * Real.sqrt (correctionSymbol τ x) := by
  dsimp only [smoothingSymbol, smoothingCompensatedSymbol]
  rw [sqrt_kb_eq hτ (massiveFrequency_pos hm k), mul_left_comm, ← Real.exp_add]
  congr 2
  unfold massiveFrequency
  ring

theorem terminalSmoothing_mul_compensated {α m τ : ℝ} (hα : 0 ≤ α) (hαmax : α ≤ 1 / 2)
    (hm : 0 < m) (hτ : 0 < τ) :
    let S := terminalSmoothing α τ hα hτ
    let C := terminalCompensated α m τ hα hαmax hm hτ
    let K := cutoffGreen m τ hm hτ
    let B := correctionRoot m τ hm hτ
    S * C = K * B ∧ C * S = B * K := by
  constructor
  · ext f : 1
    apply (torusOperatorFourierBasis 1).repr.injective
    ext k
    simp only [terminalSmoothing, terminalCompensated, ContinuousLinearMap.mul_apply,
      realFourierMultiplier_repr, cutoffGreen_repr, correctionRoot_repr, ← mul_assoc,
      ← Complex.ofReal_mul, terminal_diagonal_symbols hm hτ k]
  · ext f : 1
    apply (torusOperatorFourierBasis 1).repr.injective
    ext k
    simp only [terminalSmoothing, terminalCompensated, ContinuousLinearMap.mul_apply,
      realFourierMultiplier_repr, cutoffGreen_repr, correctionRoot_repr, ← mul_assoc,
      ← Complex.ofReal_mul]
    rw [mul_comm (smoothingCompensatedSymbol ..) (smoothingSymbol ..),
      terminal_diagonal_symbols hm hτ k, mul_comm (cutoffGreenSymbol ..) (Real.sqrt _)]

theorem correctionRoot_cutoffGreen_correctionRoot {m τ : ℝ}
    (hm : 0 < m) (hτ : 0 < τ) :
    correctionRoot m τ hm hτ * cutoffGreen m τ hm hτ * correctionRoot m τ hm hτ =
      massiveHeat m τ hτ := by
  ext f : 1
  apply (torusOperatorFourierBasis 1).repr.injective
  ext k
  simp only [ContinuousLinearMap.mul_apply, correctionRoot_repr, cutoffGreen_repr, massiveHeat_repr,
    ← mul_assoc, ← Complex.ofReal_mul]
  have hL := (correctionSymbol_pos hτ (massiveFrequency_pos hm k)).le
  rw [mul_comm (Real.sqrt _) (cutoffGreenSymbol ..), mul_assoc,
    ← pow_two, Real.sq_sqrt hL, cutoffGreenSymbol_mul_correctionSymbol hτ (massiveFrequency_pos hm k)]

theorem freeCorrection_mul_cutoffGreen {m τ : ℝ} (hm : 0 < m) (hτ : 0 < τ) :
    freeCorrection m τ hm hτ * cutoffGreen m τ hm hτ = massiveHeat m τ hτ := by
  ext f : 1
  apply (torusOperatorFourierBasis 1).repr.injective
  ext k
  simp only [ContinuousLinearMap.mul_apply, freeCorrection_repr, cutoffGreen_repr, massiveHeat_repr,
    ← mul_assoc, ← Complex.ofReal_mul]
  rw [mul_comm (correctionSymbol ..) (cutoffGreenSymbol ..),
    cutoffGreenSymbol_mul_correctionSymbol hτ (massiveFrequency_pos hm k)]

theorem massiveHeat_mul_bareGreen {m τ : ℝ} (hm : 0 < m) (hτ : 0 < τ) :
    massiveHeat m τ hτ * bareGreen m hm = bareGreen m hm * massiveHeat m τ hτ := by
  ext f : 1
  apply (torusOperatorFourierBasis 1).repr.injective
  ext k
  have hG (v : UnitTorusL2) :
      (torusOperatorFourierBasis 1).repr (bareGreen m hm v) k =
        torusFreeResolventSymbol 1 (m : ℂ) k * (torusOperatorFourierBasis 1).repr v k :=
    torusFreeResolvent_repr _ _ v k
  simp only [ContinuousLinearMap.mul_apply, massiveHeat_repr, hG]
  ring

theorem massiveHeat_norm_le_exp_mass {m τ : ℝ} (hτ : 0 < τ) :
    ‖massiveHeat m τ hτ‖ ≤ Real.exp (-(τ * m)) := by
  let a := fun k ↦ freeHeatSymbol τ (massiveFrequency m k)
  have ha (k : Grid 4) : |a k| ≤ Real.exp (-(τ * m)) := by
    simp only [a, freeHeatSymbol, neg_mul]
    rw [abs_of_nonneg (Real.exp_pos _).le]
    exact Real.exp_le_exp.mpr (neg_le_neg (mul_le_mul_of_nonneg_left (massiveFrequency_ge m k) hτ.le))
  have hEq : massiveHeat m τ hτ = realFourierMultiplier a (Real.exp_pos _).le ha := by
    ext f : 1
    apply (torusOperatorFourierBasis 1).repr.injective
    ext k
    rw [massiveHeat_repr, realFourierMultiplier_repr]
  rw [hEq]
  exact norm_realFourierMultiplier_le _ _ _

theorem norm_correctionRoot_screenedInverse_le {α m τ : ℝ} (hα : 0 ≤ α) (hαmax : α ≤ 1 / 2)
    (hm : 0 < m) (hτ : 0 < τ) {U : UnitTorusOperator}
    (hU : IsUnit (1 - U * cutoffGreen m τ hm hτ)) :
    let B := correctionRoot m τ hm hτ
    let K := cutoffGreen m τ hm hτ
    let S := terminalSmoothing α τ hα hτ
    ‖B * screenedInverse m τ hm hτ U * B‖ ≤
      Real.exp (-(τ * m)) + τ * ‖S * effectivePotential K U * S‖ := by
  let B := correctionRoot m τ hm hτ
  let K := cutoffGreen m τ hm hτ
  let S := terminalSmoothing α τ hα hτ
  let C := terminalCompensated α m τ hα hαmax hm hτ
  let V := effectivePotential K U
  obtain ⟨hSC, hCS⟩ := terminalSmoothing_mul_compensated hα hαmax hm hτ
  change S * C = K * B at hSC
  change C * S = B * K at hCS
  have hTerm :
      B * screenedInverse m τ hm hτ U * B =
        massiveHeat m τ hτ + C * (S * V * S) * C := by
    rw [screenedInverse_eq_cutoff_add_effective hm hτ hU]
    change B * (K + K * V * K) * B = _
    calc
      _ = B * K * B + (B * K) * V * (K * B) := by noncomm_ring
      _ = _ := by
        rw [show B * K * B = massiveHeat m τ hτ from correctionRoot_cutoffGreen_correctionRoot hm hτ,
          ← hSC, ← hCS]
        noncomm_ring
  change ‖B * screenedInverse m τ hm hτ U * B‖ ≤ Real.exp (-(τ * m)) + τ * ‖S * V * S‖
  rw [hTerm]
  have hC : ‖C‖ ≤ Real.sqrt τ := terminalCompensated_norm_le hα hαmax hm hτ
  have hProduct : ‖C * (S * V * S) * C‖ ≤ τ * ‖S * V * S‖ := by
    calc
      _ ≤ (‖C‖ * ‖S * V * S‖) * ‖C‖ :=
        (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _))
      _ ≤ (Real.sqrt τ * ‖S * V * S‖) * Real.sqrt τ :=
        mul_le_mul (mul_le_mul_of_nonneg_right hC (norm_nonneg _)) hC (norm_nonneg _) (by positivity)
      _ = τ * ‖S * V * S‖ := by
        rw [show Real.sqrt τ * ‖S * V * S‖ * Real.sqrt τ =
          Real.sqrt τ ^ 2 * ‖S * V * S‖ by ring, Real.sq_sqrt hτ.le]
  exact (norm_add_le _ _).trans (add_le_add (massiveHeat_norm_le_exp_mass hτ) hProduct)

end FixedMass
