import FixedMass.TerminalMultipliers

/-! Physical terminal inverse on the good event in v9, §9.3. -/

open PAM4D

noncomputable section
namespace FixedMass

local instance : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

private theorem one_sub_exp_neg_ge_half {u : ℝ} (hu : 0 ≤ u) (hu₁ : u ≤ 1) :
    u / 2 ≤ 1 - Real.exp (-u) := by
  have h := Real.add_one_le_exp u
  have hPos : 0 < 1 + u := by linarith
  have hInv := inv_anti₀ hPos (show 1 + u ≤ Real.exp u by linarith only [h])
  rw [← Real.exp_neg] at hInv
  suffices u / 2 ≤ 1 - (1 + u)⁻¹ by linarith only [this, hInv]
  have hu₂ : u * (1 + u) ≤ 2 * u := by
    nlinarith only [mul_le_mul_of_nonneg_right hu₁ hu]
  have hEq : 1 - (1 + u)⁻¹ = u / (1 + u) := by
    field_simp
  rw [hEq, div_le_div_iff₀ (by norm_num) hPos]
  linarith only [hu₂]

theorem terminal_screen_inverse_factor {α m τ : ℝ} (hα : 0 ≤ α) (hαmax : α ≤ 1 / 2)
    (hm : 0 < m) (hτ : 0 < τ) (hmτ : τ * m ≤ 1) {U : UnitTorusOperator}
    (hU : IsUnit (1 - U * cutoffGreen m τ hm hτ))
    (hGood : let S := terminalSmoothing α τ hα hτ
      ‖S * effectivePotential (cutoffGreen m τ hm hτ) U * S‖ ≤ m / 4) :
    let B := correctionRoot m τ hm hτ
    let R := screenedInverse m τ hm hτ U
    ‖B * R * B‖ ≤ 1 - τ * m / 4 ∧
      ‖Ring.inverse (1 - B * R * B)‖ ≤ 4 / (τ * m) := by
  let B := correctionRoot m τ hm hτ
  let R := screenedInverse m τ hm hτ U
  have hBRB := norm_correctionRoot_screenedInverse_le hα hαmax hm hτ hU
  have hDiff := one_sub_exp_neg_ge_half (mul_nonneg hτ.le hm.le) hmτ
  have hNorm : ‖B * R * B‖ ≤ 1 - τ * m / 4 := by
    calc
      _ ≤ Real.exp (-(τ * m)) + τ * (m / 4) :=
        hBRB.trans (add_le_add_left (mul_le_mul_of_nonneg_left hGood hτ.le) _)
      _ ≤ _ := by linarith only [hDiff]
  have hpos : 0 < τ * m / 4 := by positivity
  have ht : ‖B * R * B‖ < 1 := hNorm.trans_lt (sub_lt_self _ hpos)
  refine ⟨hNorm, (norm_ringInverse_one_sub_le ht).trans ?_⟩
  calc
    _ ≤ (τ * m / 4)⁻¹ := inv_anti₀ hpos (by linarith only [hNorm])
    _ = _ := by rw [inv_div]

theorem terminal_unScreenedInverse_isDomainInverse {α m τ : ℝ}
    (hα : 0 ≤ α) (hαmax : α ≤ 1 / 2) (hm : 0 < m) (hτ : 0 < τ) (hmτ : τ * m ≤ 1)
    {U : UnitTorusOperator} (hU : IsUnit (1 - U * cutoffGreen m τ hm hτ))
    (hGood : let S := terminalSmoothing α τ hα hτ
      ‖S * effectivePotential (cutoffGreen m τ hm hτ) U * S‖ ≤ m / 4) :
    IsDomainInverse (unScreenedOperator m U)
      (unScreenedInverse (screenedInverse m τ hm hτ U) (correctionRoot m τ hm hτ)) := by
  have h := (terminal_screen_inverse_factor hα hαmax hm hτ hmτ hU hGood).1
  exact unScreenedInverse_isDomainInverse hm hτ U (correctionRoot m τ hm hτ)
    (correctionRoot_sq hm hτ) hU (h.trans_lt (sub_lt_self _ (by positivity)))

theorem terminal_unScreenedInverse_norm_le {α m τ D : ℝ}
    (hα : 0 ≤ α) (hαmax : α ≤ 1 / 2) (hm : 0 < m) (hτ : 0 < τ) (hmτ : τ * m ≤ 1)
    {U : UnitTorusOperator} (hU : IsUnit (1 - U * cutoffGreen m τ hm hτ))
    (hGood : let S := terminalSmoothing α τ hα hτ
      ‖S * effectivePotential (cutoffGreen m τ hm hτ) U * S‖ ≤ m / 4)
    (hD : 0 ≤ D) (hR : ‖screenedInverse m τ hm hτ U‖ ≤ D * τ) :
    ‖unScreenedInverse (screenedInverse m τ hm hτ U) (correctionRoot m τ hm hτ)‖ ≤
      D * τ + 4 * D ^ 2 / m := by
  let R := screenedInverse m τ hm hτ U
  let B := correctionRoot m τ hm hτ
  let W := Ring.inverse (1 - B * R * B)
  let q := Real.sqrt τ⁻¹
  have hB : ‖B‖ ≤ q := correctionRoot_norm_le hm hτ
  have hW : ‖W‖ ≤ 4 / (τ * m) := (terminal_screen_inverse_factor hα hαmax hm hτ hmτ hU hGood).2
  have hRB : ‖R * B‖ ≤ D * τ * q :=
    (norm_mul_le _ _).trans (mul_le_mul hR hB (norm_nonneg _) (by positivity))
  have hBR : ‖B * R‖ ≤ D * τ * q := by
    rw [mul_comm (D * τ) q]
    exact (norm_mul_le _ _).trans (mul_le_mul hB hR (norm_nonneg _) (Real.sqrt_nonneg _))
  have hRBW : ‖R * B * W‖ ≤ (D * τ * q) * (4 / (τ * m)) :=
    (norm_mul_le _ _).trans
      (mul_le_mul hRB hW (norm_nonneg _) ((norm_nonneg _).trans hRB))
  have hSum : unScreenedInverse R B = R + (R * B * W) * (B * R) := by
    change R + R * B * W * B * R = _
    noncomm_ring
  change ‖unScreenedInverse R B‖ ≤ _
  rw [hSum]
  calc
    _ ≤ D * τ + ((D * τ * q) * (4 / (τ * m))) * (D * τ * q) :=
      (norm_add_le _ _).trans (add_le_add hR ((norm_mul_le _ _).trans
        (mul_le_mul hRBW hBR (norm_nonneg _) ((norm_nonneg _).trans hRBW))))
    _ = _ := by
      rw [show (D * τ * q * (4 / (τ * m))) * (D * τ * q) =
        D ^ 2 * τ ^ 2 * q ^ 2 * (4 / (τ * m)) by ring,
        show q ^ 2 = τ⁻¹ from Real.sq_sqrt (inv_nonneg.mpr hτ.le)]
      field_simp [hτ.ne', hm.ne']
      ring

set_option maxHeartbeats 1000000 in
set_option maxRecDepth 1000 in
theorem terminal_unScreenedInverse_expansion {α m τ : ℝ}
    (hα : 0 ≤ α) (hαmax : α ≤ 1 / 2) (hm : 0 < m) (hτ : 0 < τ) (hmτ : τ * m ≤ 1)
    {U : UnitTorusOperator} (hU : IsUnit (1 - U * cutoffGreen m τ hm hτ))
    (hGood : let S := terminalSmoothing α τ hα hτ
      ‖S * effectivePotential (cutoffGreen m τ hm hτ) U * S‖ ≤ m / 4) :
    let K := cutoffGreen m τ hm hτ
    let V := effectivePotential K U
    let R := screenedInverse m τ hm hτ U
    let B := correctionRoot m τ hm hτ
    let G := bareGreen m hm
    let W := Ring.inverse (1 - B * R * B)
    unScreenedInverse R B - G = G * V * G + G * V * K * B * W * B * K * V * G := by
  let K := cutoffGreen m τ hm hτ
  let V := effectivePotential K U
  let R := screenedInverse m τ hm hτ U
  let B := correctionRoot m τ hm hτ
  let G := bareGreen m hm
  let P := massiveHeat m τ hτ
  let W := Ring.inverse (1 - B * R * B)
  let S := Ring.inverse (1 - P)
  have hNorm : ‖P‖ < 1 := (massiveHeat_norm_le_exp_mass hτ).trans_lt
    (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr (mul_pos hτ hm)))
  have hP : IsUnit (1 - P) := isUnit_one_sub_of_norm_lt_one hNorm
  have hL : B * B * K = P := by
    change (correctionRoot m τ hm hτ * correctionRoot m τ hm hτ) * K = P
    rw [correctionRoot_sq]
    exact freeCorrection_mul_cutoffGreen hm hτ
  have hK : K * B * B = P := by
    change K * correctionRoot m τ hm hτ * correctionRoot m τ hm hτ = P
    rw [mul_assoc, correctionRoot_sq]
    exact cutoffGreen_comp_correction hm hτ
  have hGK : G * (1 - P) = K :=
    (cutoffGreen_eq_bareGreen_comp hm hτ).symm
  have hKG : (1 - P) * G = K := by
    have hPG : P * G = G * P := massiveHeat_mul_bareGreen hm hτ
    rw [sub_mul, one_mul, hPG]
    simpa only [mul_sub, mul_one] using hGK
  have hInv : IsUnit (1 - B * R * B) := by
    have h := (terminal_screen_inverse_factor hα hαmax hm hτ hmτ hU hGood).1
    exact isUnit_one_sub_of_norm_lt_one (h.trans_lt (sub_lt_self _ (by positivity)))
  have hV : R - K = K * V * K := by
    have h := screenedInverse_eq_cutoff_add_effective hm hτ hU
    exact sub_eq_iff_eq_add'.mpr h
  change unScreenedInverse R B - G = G * V * G + G * V * K * B * W * B * K * V * G
  exact terminal_resolvent_expansion (R := R) (K := K) (G := G) (V := V) (B := B) (W := W)
    (leftK := S) (rightK := S)
    (by rw [hK]; exact Ring.inverse_mul_cancel _ hP)
    (by rw [hL]; exact Ring.mul_inverse_cancel _ hP)
    (by rw [hK]; exact hKG)
    (by rw [hL]; exact hGK)
    (Ring.inverse_mul_cancel _ hInv) (Ring.mul_inverse_cancel _ hInv) hV

end FixedMass
