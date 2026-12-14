import PAM4D.EndpointAnchoredSources
import PAM4D.AngledDaughterSmoothing

/-!
# Complete endpoint bounds for the physical Wilson source
-/

open Function MeasureTheory
open scoped Classical ContinuousMap ENNReal

noncomputable section
namespace PAM4D

variable {L : ℝ} [Fact (0 < L)]
local notation "T" => PAMTorus L
local notation "haar" => (volume : Measure (PAMTorus L))

local instance wilsonEndHaarNegInvariant : (volume : Measure (PAMTorus L)).IsNegInvariant := by
  constructor
  rw [volume_pi]
  exact (measurePreserving_pi (fun _ : Fin 4 ↦ (volume : Measure (AddCircle L)))
    (fun _ : Fin 4 ↦ (volume : Measure (AddCircle L)))
    (fun _ ↦ Measure.measurePreserving_neg (volume : Measure (AddCircle L)))).map_eq

private theorem wilsonRadius_pos_direct {ρ γ s : ℝ} (hρ : 0 < ρ) (hγ : 0 < γ) (hs : 0 < s) :
    0 < wilsonRadius ρ γ s := by
  by_cases h : s ≤ ρ ^ 2
  · rw [wilsonRadius, if_pos h]
    exact Real.sqrt_pos.mpr hs
  · have hLower := (wilson_tail_radius_bounds hρ hγ.le (le_of_not_ge h)).1
    rw [wilsonRadius, if_neg h]
    exact hρ.trans_le hLower

/-- The two complete source estimates for the actual deconvolved connector.
The constant is uniform in the period, time and sizes of all endpoint blocks. -/
theorem compactTorusAngledWilsonConnector_complete_endpoint_bounds (P : ℕ) {ρ γ δ c : ℝ}
    (hρ : 0 < ρ) (hρ₁ : ρ ≤ 1) (hγ : 0 < γ) (hδ : 0 ≤ δ)
    (hc : 0 < c) (hc₁ : c ≤ 1) (hsmall : 2 * δ * (Real.exp (2 * γ)) ^ 2 ≤ c / 2) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ (L : ℝ) [Fact (0 < L)] {s : ℝ} (u m : ℂ),
      1 ≤ L → 0 < s → ‖u‖ = 1 → c ≤ u.re → 1 ≤ (m * u).re →
      let r := wilsonRadius ρ γ s
      let H := compactTorusAngledWilsonConnector L ρ γ δ s u m
      (∀ {I : Type} [Fintype I] (i : I) (k : ℕ) (F : (Option (Option I) → PAMTorus L) → ℂ),
        Measurable F → (∀ a z, F (fun j ↦ a + z j) = F z) →
        aritySpatialScale r k * endpointAnchoredNorm r P (endpointUpwardSource F H) ≤
          ENNReal.ofReal B * (aritySpatialScale r (k + 1) * endpointAnchoredNorm r P F)) ∧
      (∀ {I J : Type} [Fintype I] [Fintype J] (i : I) {k a b : ℕ}, a + b = k + 1 →
        ∀ (F : (Option I → PAMTorus L) → ℂ) (G : (Option J → PAMTorus L) → ℂ),
          Measurable F → Measurable G → Continuous F → Continuous G →
          (∀ a z, F (fun j ↦ a + z j) = F z) → (∀ a z, G (fun j ↦ a + z j) = G z) →
        aritySpatialScale r k * endpointAnchoredNorm r P (endpointBinarySource F G H) ≤
          ENNReal.ofReal B * (aritySpatialScale r a * endpointAnchoredNorm r P F) *
            (aritySpatialScale r b * endpointAnchoredNorm r P G)) := by
  obtain ⟨B, hB, hMain⟩ := compactTorusAngledWilsonConnector_bounds P hρ hρ₁ hγ hδ hc hc₁ hsmall
  refine ⟨B, hB, ?_⟩
  intro L hL s u m hL₁ hs hu hSector hm r H
  obtain ⟨hθ, hSup, hRow⟩ := hMain L u m hL₁ hs hu hSector hm
  have hr : 0 < r := wilsonRadius_pos_direct hρ hγ hs
  have hHM : Measurable H := measurable_const.mul (compactTorusComplexHeat4_measurable L hθ)
  have hHI : Integrable H :=
    (compactTorusComplexHeat4_integrable L _ hθ).const_mul _
  constructor
  · intro I _ i k F hF hFS
    let K := ⨆ z : PAMTorus L, ‖H z‖ₑ
    have hScaled : ENNReal.ofReal (r ^ 2) * K ≤ ENNReal.ofReal B := by
      change ENNReal.ofReal (r ^ 2) * (⨆ z : PAMTorus L, ‖H z‖ₑ) ≤ _
      rw [ENNReal.mul_iSup]
      exact iSup_le hSup
    have hK (z : PAMTorus L) : ‖H z‖ₑ ≤ K := le_iSup (fun d : PAMTorus L ↦ ‖H d‖ₑ) z
    exact endpointAnchoredNorm_upward_normalized i hr P k F H hF hHM hFS K _ hK hScaled
  · intro I J _ _ i k a b hab F G hF hG hFC hGC hFS hGS
    have hScaled : ENNReal.ofReal (r⁻¹ ^ 2) *
        (∫⁻ d : PAMTorus L, compactTorusHeatWeight L r P d * ‖H d‖ₑ) ≤ ENNReal.ofReal B := by
      let f (d : PAMTorus L) := compactTorusHeatWeight L r P d * ‖H d‖ₑ
      have hNeg : (∫⁻ d : PAMTorus L, f (-d)) = ∫⁻ d : PAMTorus L, f d := lintegral_neg_eq_self f
      change ENNReal.ofReal (r⁻¹ ^ 2) * (∫⁻ d : PAMTorus L, f d) ≤ _
      rw [← hNeg]
      simpa only [zero_sub] using hRow (0 : PAMTorus L)
    refine endpointAnchoredNorm_binary_normalized i hr P hab F G H hF hG hHM hFS hGS ?_ _ hScaled
    intro x y
    let f : C(PAMTorus L, ℂ) := ⟨fun η ↦ F (unoptionEndpoints (x, η)),
      hFC.comp (continuous_unoptionEndpoints.comp (continuous_const.prodMk continuous_id))⟩
    let g : C(PAMTorus L, ℂ) := ⟨fun ζ ↦ G (unoptionEndpoints (y, ζ)),
      hGC.comp (continuous_unoptionEndpoints.comp (continuous_const.prodMk continuous_id))⟩
    exact uvEndpointConnector_integrable volume hHM hHI f g

end PAM4D
