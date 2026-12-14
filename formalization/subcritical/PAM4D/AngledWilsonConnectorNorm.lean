import PAM4D.AngledConnectorNorm

/-!
# Uniform sectorial contraction coefficients through the Wilson path
-/

open MeasureTheory
open scoped ENNReal

noncomputable section
namespace PAM4D

/- The positive Gaussian time in the sectorial majorant can differ by a
constant factor from the path time. This factor only changes the weighted
row constant. -/
private theorem expanded_heat_ratio_bound {D s r t : ℝ} (hD : 1 ≤ D)
    (hr : 0 < r) (ht : t ≤ D * s) (P : ℕ) :
    (1 + Real.sqrt t / r) ^ P ≤ (Real.sqrt D) ^ P * (1 + Real.sqrt s / r) ^ P := by
  have hSD : 1 ≤ Real.sqrt D := by simpa only [Real.sqrt_one] using Real.sqrt_le_sqrt hD
  have hT : Real.sqrt t / r ≤ Real.sqrt D * (Real.sqrt s / r) := by
    rw [← mul_div_assoc, ← Real.sqrt_mul (zero_le_one.trans hD)]
    exact div_le_div_of_nonneg_right (Real.sqrt_le_sqrt ht) hr.le
  rw [← mul_pow, mul_add, mul_one]
  exact pow_le_pow_left₀ (by positivity) (add_le_add hSD hT) P

/-- Uniform compact-torus connector bounds for the actual complex heat
kernel, with the head and tail amplitudes of the physical path. -/
theorem compactTorusComplexConnector_uniform (P : ℕ) {ρ R Γ κ a b : ℝ}
    (hρ : 0 < ρ) (hρ₁ : ρ ≤ 1) (hΓ : 0 ≤ Γ) (hκ : 0 < κ) (ha : 0 < a) (hb : 1 ≤ b) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (L : ℝ) [Fact (0 < L)] {r s : ℝ} {θ : ℂ} (c : ℂ),
      1 ≤ L → 0 < r → 0 < s → θ ≠ 0 → κ * ‖θ‖ ≤ θ.re →
      a * s ≤ ‖θ‖ / κ → ‖θ‖ / κ ≤ b * s →
      (s ≤ ρ ^ 2 ∧ r ^ 2 = s ∧ ‖c‖ ≤ 2 * s ∨
        ρ ^ 2 ≤ s ∧ ρ ≤ r ∧ r ≤ R ∧ ‖c‖ ≤ Γ * Real.exp (-s / 2)) →
      (∀ z : PAMTorus L, ENNReal.ofReal (r ^ 2) * ‖c * compactTorusComplexHeat4 L θ z‖ₑ ≤
        ENNReal.ofReal C) ∧
      (∀ η : PAMTorus L, ENNReal.ofReal (r⁻¹ ^ 2) *
        (∫⁻ ζ, compactTorusHeatWeight L r P (η - ζ) *
          ‖c * compactTorusComplexHeat4 L θ (η - ζ)‖ₑ) ≤ ENNReal.ofReal C) := by
  obtain ⟨Csup, Cmom, hCsup, hCmom, hProfile⟩ := compactTorusComplexConnector_profile_bounds P hκ
  let S := κ⁻¹ ^ 2 * Csup
  let M := κ⁻¹ ^ 2 * Cmom * (Real.sqrt b) ^ P
  let hS := 2 * S * (a⁻¹ ^ 2 + 1)
  let hM := 2 * M * (2 : ℝ) ^ P
  let tS := R ^ 2 * Γ * S * ((a * ρ ^ 2)⁻¹ ^ 2 + 1)
  let tM := ρ⁻¹ ^ 2 * Γ * M * Real.exp (((P : ℝ) / ρ) ^ 2 / 2)
  let C := hS + hM + tS + tM
  have hS₀ : 0 ≤ S := mul_nonneg (sq_nonneg _) hCsup
  have hM₀ : 0 ≤ M := mul_nonneg (mul_nonneg (sq_nonneg _) hCmom) (pow_nonneg (Real.sqrt_nonneg _) _)
  have hheadS : 0 ≤ hS := by dsimp [hS]; positivity
  have hheadM : 0 ≤ hM := by dsimp [hM]; positivity
  have htailS : 0 ≤ tS := by dsimp [tS]; positivity
  have htailM : 0 ≤ tM := by dsimp [tM]; positivity
  refine ⟨C, by dsimp [C]; positivity, ?_⟩
  intro L hL r s θ c hL₁ hr hs hθ hsector htimeLo htimeHi hbranch
  let t := ‖θ‖ / κ
  obtain ⟨hSup, hMom⟩ := hProfile L hr hθ hsector c
  have hratio := expanded_heat_ratio_bound hb hr htimeHi P
  have hNonnegSup : 0 ≤ S * (t⁻¹ ^ 2 + L⁻¹ ^ 4) := by positivity
  have hNonnegMom : 0 ≤ M * (1 + Real.sqrt s / r) ^ P := by positivity
  have hMomentScale :
      r⁻¹ ^ 2 * (‖c‖ * κ⁻¹ ^ 2 * (Cmom * (1 + Real.sqrt t / r) ^ P)) ≤
        r⁻¹ ^ 2 * (‖c‖ * (M * (1 + Real.sqrt s / r) ^ P)) := by
    calc
      _ ≤ r⁻¹ ^ 2 * (‖c‖ * κ⁻¹ ^ 2 * (Cmom * ((Real.sqrt b) ^ P * (1 + Real.sqrt s / r) ^ P))) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left hratio hCmom) (mul_nonneg (norm_nonneg _) (sq_nonneg _))) (sq_nonneg _)
      _ = _ := by dsimp [M]; ring
  have hCosts :
      r ^ 2 * (‖c‖ * (S * (t⁻¹ ^ 2 + L⁻¹ ^ 4))) ≤ C ∧
      r⁻¹ ^ 2 * (‖c‖ * (M * (1 + Real.sqrt s / r) ^ P)) ≤ C := by
    rcases hbranch with ⟨hsρ, hr2, hamp⟩ | ⟨hρs, hρr, hrR, hamp⟩
    · have hperiod : s ≤ L ^ 2 := hsρ.trans (pow_le_pow_left₀ hρ.le (hρ₁.trans hL₁) 2)
      have hR : Real.sqrt s = r := by rw [← hr2, Real.sqrt_sq hr.le]
      have hInv : r⁻¹ ^ 2 = s⁻¹ := by rw [inv_pow, hr2]
      constructor
      · calc
          _ ≤ s * (2 * s) * (S * (t⁻¹ ^ 2 + L⁻¹ ^ 4)) := by
            rw [hr2]
            simpa only [mul_assoc] using mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left hamp hs.le) hNonnegSup
          _ ≤ hS := connector_head_sup_bound hs ha (Fact.out : 0 < L) hS₀ htimeLo hperiod
          _ ≤ C := by dsimp [C]; linarith
      · calc
          _ ≤ s⁻¹ * (2 * s) * (M * (1 + Real.sqrt s / Real.sqrt s) ^ P) := by
            rw [hInv, hR]
            have hM' : 0 ≤ M * (1 + Real.sqrt s / r) ^ P := hNonnegMom
            simpa only [mul_assoc, hR] using mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left hamp (inv_nonneg.mpr hs.le)) hM'
          _ ≤ hM := by
            simpa only [hM, Real.rpow_natCast] using
              connector_head_moment_bound hs le_rfl hM₀ (Nat.cast_nonneg P)
          _ ≤ C := by dsimp [C]; linarith
    · constructor
      · calc
          _ ≤ r ^ 2 * (Γ * Real.exp (-s / 2)) * (S * (t⁻¹ ^ 2 + L⁻¹ ^ 4)) := by
            simpa only [mul_assoc] using mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left hamp (sq_nonneg r)) hNonnegSup
          _ ≤ tS := connector_tail_sup_bound hρ ha hρs hL₁ hS₀ hΓ hr.le hrR htimeLo
          _ ≤ C := by dsimp [C]; linarith
      · calc
          _ ≤ r⁻¹ ^ 2 * (Γ * Real.exp (-s / 2)) * (M * (1 + Real.sqrt s / r) ^ P) := by
            simpa only [mul_assoc] using mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left hamp (sq_nonneg r⁻¹)) hNonnegMom
          _ ≤ tM := by
            simpa only [tM, Real.rpow_natCast] using
              connector_tail_moment_bound hρ hρr hs.le le_rfl hΓ hM₀ (Nat.cast_nonneg P)
          _ ≤ C := by dsimp [C]; linarith
  constructor
  · intro z
    refine (mul_le_mul_left' (hSup z) _).trans ?_
    rw [← ENNReal.ofReal_mul (sq_nonneg r)]
    apply ENNReal.ofReal_le_ofReal
    convert hCosts.1 using 1
    dsimp [S, t]
    ring
  · intro η
    refine (mul_le_mul_left' (hMom η) _).trans ?_
    rw [← ENNReal.ofReal_mul (sq_nonneg r⁻¹)]
    exact ENNReal.ofReal_le_ofReal (hMomentScale.trans hCosts.2)

/-- The physical complex connector after the two exterior heat factors
have been removed. -/
def compactTorusAngledWilsonConnector (L : ℝ) [Fact (0 < L)]
    (ρ γ δ s : ℝ) (u m : ℂ) (z : PAMTorus L) : ℂ :=
  let r := wilsonRadius ρ γ s
  let θ := u * (s : ℂ) - (2 * δ * r ^ 2 : ℝ)
  u * wilsonAmplitude ρ γ s (m * u) * compactTorusComplexHeat4 L θ z

/-- Uniform weighted contraction bounds for the actual deconvolved
complex connector along the head and tail of the Wilson path. -/
theorem compactTorusAngledWilsonConnector_bounds (P : ℕ) {ρ γ δ c : ℝ}
    (hρ : 0 < ρ) (hρ₁ : ρ ≤ 1) (hγ : 0 < γ) (hδ : 0 ≤ δ)
    (hc : 0 < c) (hc₁ : c ≤ 1) (hsmall : 2 * δ * (Real.exp (2 * γ)) ^ 2 ≤ c / 2) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ (L : ℝ) [Fact (0 < L)] {s : ℝ} (u m : ℂ),
      1 ≤ L → 0 < s → ‖u‖ = 1 → c ≤ u.re → 1 ≤ (m * u).re →
      let r := wilsonRadius ρ γ s
      let θ := u * (s : ℂ) - (2 * δ * r ^ 2 : ℝ)
      let H := compactTorusAngledWilsonConnector L ρ γ δ s u m
      0 < θ.re ∧
      (∀ z, ENNReal.ofReal (r ^ 2) * ‖H z‖ₑ ≤ ENNReal.ofReal B) ∧
      (∀ η : PAMTorus L, ENNReal.ofReal (r⁻¹ ^ 2) *
        (∫⁻ ζ, compactTorusHeatWeight L r P (η - ζ) * ‖H (η - ζ)‖ₑ) ≤ ENNReal.ofReal B) := by
  let b := Real.exp (2 * γ)
  let κ := c / 4
  have hb : 1 ≤ b := Real.one_le_exp_iff.mpr (by positivity)
  have hκ : 0 < κ := by dsimp [κ]; positivity
  have hκ' : κ ≤ 2 := by dsimp [κ]; linarith
  have hHi : (1 : ℝ) ≤ 2 / κ := (le_div_iff₀ hκ).mpr (by simpa only [one_mul] using hκ')
  obtain ⟨B, hB, hBounds⟩ := compactTorusComplexConnector_uniform P (R := b * ρ) (Γ := γ⁻¹)
    (a := 1) hρ hρ₁ (inv_nonneg.mpr hγ.le) hκ zero_lt_one hHi
  refine ⟨B, hB, ?_⟩
  intro L hL s u m hL₁ hs hu hSector hm r θ H
  let C := wilsonAmplitude ρ γ s (m * u)
  have hAmp : ‖u * C‖ = ‖C‖ := by rw [norm_mul, hu, one_mul]
  have hpieces : 0 < r ∧ r ^ 2 ≤ b ^ 2 * s ∧
      (s ≤ ρ ^ 2 ∧ r ^ 2 = s ∧ ‖u * C‖ ≤ 2 * s ∨
        ρ ^ 2 ≤ s ∧ ρ ≤ r ∧ r ≤ b * ρ ∧ ‖u * C‖ ≤ γ⁻¹ * Real.exp (-s / 2)) := by
    by_cases h : s ≤ ρ ^ 2
    · have hR : r = Real.sqrt s := if_pos h
      have hR2 : r ^ 2 = s := by rw [hR, Real.sq_sqrt hs.le]
      have hScale : r ^ 2 ≤ b ^ 2 * s := by
        rw [hR2]
        simpa only [one_pow, one_mul] using
          mul_le_mul_of_nonneg_right (pow_le_pow_left₀ zero_le_one hb 2) hs.le
      refine ⟨hR ▸ Real.sqrt_pos.mpr hs, hScale, Or.inl ⟨h, hR2, ?_⟩⟩
      rw [hAmp]
      change ‖((wilsonClockJacobian ρ γ s : ℝ) : ℂ) * Complex.exp (-((m * u) * (s : ℂ)))‖ ≤ _
      have hRe : (-((m * u) * (s : ℂ))).re = -(m * u).re * s := by
        simp [Complex.mul_re]
        ring
      rw [wilsonClockJacobian, if_pos h, norm_mul, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg (by positivity), Complex.norm_exp, hRe]
      simpa only [mul_one] using mul_le_mul_of_nonneg_left
        (Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (by linarith) hs.le))
        (show 0 ≤ 2 * s by positivity)
    · have hR : r = wilsonTailRadius ρ γ s := if_neg h
      obtain ⟨hlo, hhi⟩ := wilson_tail_radius_bounds hρ hγ.le (le_of_not_ge h)
      rw [← hR] at hlo hhi
      have hr := hρ.trans_le hlo
      have hScale : r ^ 2 ≤ b ^ 2 * s := calc
        _ ≤ (b * ρ) ^ 2 := pow_le_pow_left₀ hr.le hhi 2
        _ = b ^ 2 * ρ ^ 2 := mul_pow b ρ 2
        _ ≤ _ := mul_le_mul_of_nonneg_left (le_of_not_ge h) (sq_nonneg b)
      refine ⟨hr, hScale, Or.inr ⟨le_of_not_ge h, hlo, hhi, ?_⟩⟩
      rw [hAmp]
      change ‖((wilsonClockJacobian ρ γ s : ℝ) : ℂ) * Complex.exp (-((m * u) * (s : ℂ)))‖ ≤ _
      rw [wilsonClockJacobian, if_neg h]
      exact connector_tail_amplitude hγ hs.le (m * u) hm
  obtain ⟨hθ, hRe, hTop, hSec⟩ :=
    angledHeat_shortTime_sector hu hc hSector hs hδ hpieces.2.1 hsmall
  have hθ₀ : θ ≠ 0 := fun he ↦ hθ.ne' (congrArg Complex.re he)
  have hTimeLo : 1 * s ≤ ‖θ‖ / κ := by
    rw [one_mul, le_div_iff₀ hκ, mul_comm]
    exact (mul_le_mul_of_nonneg_right (by dsimp [κ]; linarith) hs.le).trans (hRe.trans (Complex.re_le_norm θ))
  have hTimeHi : ‖θ‖ / κ ≤ (2 / κ) * s :=
    (div_le_div_of_nonneg_right hTop hκ.le).trans_eq (by ring)
  exact ⟨hθ, hBounds L (u * C) hL₁ hpieces.1 hs hθ₀ hSec hTimeLo hTimeHi hpieces.2.2⟩

/-- Forward heat smoothing in the exterior endpoints gives the actual
connector that appears after differentiating in the Wilson clock. -/
theorem compactTorusAngledWilsonConnector_smoothing (L : ℝ) [Fact (0 < L)]
    {ρ γ δ s : ℝ} (hs : 0 < s) {u m : ℂ} (hδ : 0 < δ) (x y : PAMTorus L) :
    let r := wilsonRadius ρ γ s
    let θ := u * (s : ℂ) - (2 * δ * r ^ 2 : ℝ)
    0 < r → 0 < θ.re →
    (∫ z : PAMTorus L × PAMTorus L,
      (compactTorusHeat4 L (δ * r ^ 2) (x - z.1) : ℂ) *
        (compactTorusHeat4 L (δ * r ^ 2) (y - z.2) : ℂ) *
          compactTorusAngledWilsonConnector L ρ γ δ s u m (z.1 - z.2) ∂(volume.prod volume)) =
      wilsonClockJacobian ρ γ s • angledHeatPathIntegrand4 L u m s (x - y) := by
  intro r θ hr hθ
  let amplitude := u * wilsonAmplitude ρ γ s (m * u)
  have hForward := compactComplexConnector_pair_smoothing L
    (show 0 < δ * r ^ 2 by positivity) hθ amplitude x y
  have hTimeEq : θ + 2 * ((δ * r ^ 2 : ℝ) : ℂ) = u * (s : ℂ) := by
    dsimp only [θ]
    push_cast
    ring
  rw [hTimeEq] at hForward
  refine hForward.trans ?_
  simp only [amplitude, wilsonAmplitude, angledHeatPathIntegrand4, angledTorusHeat4, if_pos hs,
    Complex.real_smul]
  ring

end PAM4D
