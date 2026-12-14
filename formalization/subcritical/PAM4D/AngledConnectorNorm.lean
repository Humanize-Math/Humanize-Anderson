import PAM4D.AngledHeatPath
import PAM4D.UltravioletKernels

/-!
# Supremum and Haar row bounds for angled connectors
-/

open Function MeasureTheory
open scoped ENNReal

noncomputable section
namespace PAM4D

variable (L : ℝ) [Fact (0 < L)]

local instance angledConnectorVolumeNegInvariant : (volume : Measure (PAMTorus L)).IsNegInvariant := by
  constructor
  rw [volume_pi]
  exact (measurePreserving_pi (fun _ : Fin 4 ↦ (volume : Measure (AddCircle L)))
    (fun _ : Fin 4 ↦ (volume : Measure (AddCircle L)))
    (fun _ ↦ Measure.measurePreserving_neg (volume : Measure (AddCircle L)))).map_eq

/-- On the actual compact Haar torus, the complex kernel is dominated by
the spatially corresponding positive heat kernel in its sector. -/
theorem compactTorusComplexHeat4_sector_bound {κ : ℝ} {θ : ℂ}
    (hκ : 0 < κ) (hθ : θ ≠ 0) (hSector : κ * ‖θ‖ ≤ θ.re) (x : PAMTorus L) :
    ‖compactTorusComplexHeat4 L θ x‖ ≤ κ⁻¹ ^ 2 * compactTorusHeat4 L (‖θ‖ / κ) x :=
  (periodComplexHeat4_sector_bound (Fact.out : 0 < L) hκ hθ hSector (torusRepresentative4 L x)).2

/-- The two connector bounds on Haar measure used in upward and binary
contractions. The complex time may be the deconvolved connector time. -/
theorem compactTorusComplexConnector_profile_bounds (P : ℕ) {κ : ℝ} (hκ : 0 < κ) :
    ∃ Csup Cmoment : ℝ, 0 ≤ Csup ∧ 0 ≤ Cmoment ∧ ∀ (L : ℝ) [Fact (0 < L)] {r : ℝ} {θ : ℂ},
      0 < r → θ ≠ 0 → κ * ‖θ‖ ≤ θ.re → ∀ c : ℂ,
      (∀ z : PAMTorus L, ‖c * compactTorusComplexHeat4 L θ z‖ₑ ≤
        ENNReal.ofReal (‖c‖ * κ⁻¹ ^ 2 * (Csup * ((‖θ‖ / κ)⁻¹ ^ 2 + L⁻¹ ^ 4)))) ∧
      (∀ a : PAMTorus L, (∫⁻ z, compactTorusHeatWeight L r P (a - z) *
        ‖c * compactTorusComplexHeat4 L θ (a - z)‖ₑ) ≤
        ENNReal.ofReal (‖c‖ * κ⁻¹ ^ 2 * (Cmoment * (1 + Real.sqrt (‖θ‖ / κ) / r) ^ P))) := by
  obtain ⟨Csup, Cmoment, hs, hm, hReal⟩ := periodWilsonConnector_profile_bounds P
  refine ⟨Csup, Cmoment, hs, hm, ?_⟩
  intro L hL r θ hr hθ hSector c
  let t := ‖θ‖ / κ
  let c₀ : ℂ := ((‖c‖ * κ⁻¹ ^ 2 : ℝ) : ℂ)
  have ht : 0 < t := div_pos (norm_pos_iff.mpr hθ) hκ
  have hc : 0 ≤ ‖c‖ * κ⁻¹ ^ 2 := mul_nonneg (norm_nonneg _) (sq_nonneg _)
  have hC : ‖c₀‖ = ‖c‖ * κ⁻¹ ^ 2 := by simp [c₀, abs_of_nonneg hc]
  obtain ⟨hSup, hMoment⟩ := hReal (Fact.out : 0 < L) hr ht c₀
  have hDom (z : PAMTorus L) :
      ‖c * compactTorusComplexHeat4 L θ z‖ₑ ≤
        ‖periodWilsonConnector L t c₀ (torusRepresentative4 L z)‖ₑ := by
    rw [← ofReal_norm_eq_enorm, ← ofReal_norm_eq_enorm, norm_mul]
    apply ENNReal.ofReal_le_ofReal
    calc
      _ ≤ ‖c‖ * (κ⁻¹ ^ 2 * compactTorusHeat4 L t z) :=
        mul_le_mul_of_nonneg_left (compactTorusComplexHeat4_sector_bound L hκ hθ hSector z) (norm_nonneg _)
      _ = _ := by
        rw [periodWilsonConnector, norm_mul, hC, Complex.norm_real,
          Real.norm_eq_abs, abs_of_nonneg ENNReal.toReal_nonneg]
        simp only [compactTorusHeat4, periodHeat4Real, mul_assoc]
  constructor
  · intro z
    exact (hDom z).trans (by simpa only [hC] using hSup (torusRepresentative4 L z))
  · intro a
    let w := compactTorusHeatWeight L r P
    let q (z : PAMTorus L) := ‖c₀ * (compactTorusHeat4 L t z : ℂ)‖ₑ
    have hq : Measurable q := by
      have hHeat := Complex.continuous_ofReal.measurable.comp (compactTorusHeat4_measurable L t)
      exact (measurable_const.mul hHeat).enorm
    have hDom' (z : PAMTorus L) : ‖c * compactTorusComplexHeat4 L θ z‖ₑ ≤ q z := by
      simpa only [q, periodWilsonConnector, compactTorusHeat4, periodHeat4Real] using hDom z
    calc
      _ ≤ ∫⁻ z, w (a - z) * q (a - z) :=
        lintegral_mono fun z ↦ mul_le_mul_left' (hDom' (a - z)) _
      _ = ∫⁻ z, w z * q z := lintegral_sub_left_eq_self (fun z ↦ w z * q z) a
      _ = ∫⁻ z in periodCell L, periodHeatWeight L r P z * ‖periodWilsonConnector L t c₀ z‖ₑ := by
        rw [← (torusProjection4_measurePreserving L).lintegral_comp
          ((compactTorusHeatWeight_measurable L r P).mul hq)]
        apply lintegral_congr
        intro z
        change compactTorusHeatWeight L r P (torusProjection4 L z) * q (torusProjection4 L z) = _
        rw [compactTorusHeatWeight_projection]
        simp only [q, compactTorusHeat4_projection, periodHeat4Real, periodWilsonConnector]
      _ ≤ _ := by simpa only [sub_zero, hC] using hMoment (0 : Coordinates 4)

/-- Removal of two real heat factors from the complex connector as an
exact Haar product integral. -/
theorem compactComplexConnector_pair_smoothing {t : ℝ} (ht : 0 < t)
    {θ : ℂ} (hθ : 0 < θ.re) (c : ℂ) (x y : PAMTorus L) :
    (∫ z : PAMTorus L × PAMTorus L,
      (compactTorusHeat4 L t (x - z.1) : ℂ) * (compactTorusHeat4 L t (y - z.2) : ℂ) *
        (c * compactTorusComplexHeat4 L θ (z.1 - z.2)) ∂(volume.prod volume)) =
      c * compactTorusComplexHeat4 L (θ + 2 * (t : ℂ)) (x - y) := by
  let x₀ := torusRepresentative4 L x
  let y₀ := torusRepresentative4 L y
  let p (z : PAMTorus L) := (compactTorusHeat4 L t z : ℂ)
  let H (z : PAMTorus L) := c * compactTorusComplexHeat4 L θ z
  let F (z : PAMTorus L × PAMTorus L) := p (x - z.1) * p (y - z.2) * H (z.1 - z.2)
  have hp : Measurable p := Complex.continuous_ofReal.measurable.comp (compactTorusHeat4_measurable L t)
  have hH : Measurable H := measurable_const.mul (compactTorusComplexHeat4_measurable L hθ)
  have hF : Measurable F :=
    ((hp.comp (measurable_const.sub measurable_fst)).mul (hp.comp (measurable_const.sub measurable_snd))).mul
      (hH.comp (measurable_fst.sub measurable_snd))
  have hMP := torusProjection4_measurePreserving L
  letI : IsFiniteMeasure (periodMeasure4 L) := periodMeasure4_finite (Fact.out : 0 < L)
  have hProd := hMP.prod hMP
  change (∫ z, F z ∂(volume.prod volume)) = _
  rw [← hProd.map_eq, integral_map hProd.measurable.aemeasurable hF.aestronglyMeasurable]
  have hx : torusProjection4 L x₀ = x := torusProjection4_representative L x
  have hy : torusProjection4 L y₀ = y := torusProjection4_representative L y
  have hFirst (z : Coordinates 4 × Coordinates 4) :
      (Prod.map (torusProjection4 L) (torusProjection4 L) z).1 = torusProjection4 L z.1 := rfl
  have hSecond (z : Coordinates 4 × Coordinates 4) :
      (Prod.map (torusProjection4 L) (torusProjection4 L) z).2 = torusProjection4 L z.2 := rfl
  simp only [F, p, H, hFirst, hSecond, ← hx, ← hy, ← torusProjection4_sub,
    compactTorusHeat4_projection, compactTorusComplexHeat4_projection]
  have h := periodComplexConnector_pair_smoothing (Fact.out : 0 < L) ht hθ c x₀ y₀
  simpa only [kernelSmoothing, pairSmoothingKernel, torusHeat4, periodHeat4Real, mul_assoc] using h

end PAM4D
