import PAM4D.WilsonUVBareMassDilation
import PAM4D.WilsonMeanProjectionSource

/-!
# Remove the bare diagonal at the ultraviolet mean entry
-/

open Function MeasureTheory Polynomial Finset
open scoped BigOperators Classical ContinuousMap Polynomial ENNReal

noncomputable section
namespace PAM4D

variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
variable {L ε : ℝ} [Fact (0 < L)] [Fact (0 < L/ε)]
local notation "T" => PAMTorus L
local notation "U" => PAMTorus (L/ε)

theorem wilsonFullHeatDiagonal_mean_eq_uv {δ : ℝ} (hδ : 0 < δ) (z : Fin 1 × Bool → T) :
    wilsonFullHeatDiagonal δ z = physicalUVDiagonal4 L δ (z (0,true) - z (0,false)) := by
  unfold wilsonFullHeatDiagonal
  simp_rw [Fintype.prod_prod_type, Fin.prod_univ_one, Fintype.prod_bool]
  have h (a : T) : compactTorusHeat4 L δ (z (0,false)-a) = compactTorusHeat4 L δ (a-z (0,false)) := by
    rw [← neg_sub, compactTorusHeat4_neg]
  simp_rw [h]
  simpa only [one_mul] using physicalUVBareHeatSandwich hδ (1 : ℂ) (z (0,true)) (z (0,false))

theorem wilsonFullHeatDiagonal_mean_uvDilation (hε : 0 < ε) {δ : ℝ} (hδ : 0 < δ) (z : Fin 1 × Bool → U) :
    wilsonFullHeatDiagonal (δ * ε^2) (torusUVDilation L ε ∘ z) =
      (ε : ℂ)⁻¹ ^ 4 * wilsonFullHeatDiagonal δ z := by
  rw [wilsonFullHeatDiagonal_mean_eq_uv (mul_pos hδ (sq_pos_of_pos hε)), wilsonFullHeatDiagonal_mean_eq_uv hδ]
  unfold physicalUVDiagonal4
  simp only [Function.comp_apply, ← torusUVDilation_sub]
  rw [show δ * ε^2 + δ * ε^2 = ε^2 * (δ+δ) by ring]
  exact_mod_cast torusUVDilation_heat hε (δ+δ) (z (0,true) - z (0,false))

theorem wilsonProjectedEndpointNorm_add_diagonal {I : Type*} [Fintype I] {n : ℕ}
    (e : Fin (n+1) ≃ I) (r : ℝ) (p : ℕ) {δ : ℝ} (hδ : 0 < δ) {F : (I → T) → ℂ}
    (hF : Continuous F) (a : ℂ) :
    wilsonProjectedEndpointNorm e r p δ (fun z ↦ F z + a * wilsonFullHeatDiagonal δ z) =
      wilsonProjectedEndpointNorm e r p δ F := by
  let f := wilsonEndpointRelativeProfile e F
  let g (z : Fin n → T) := a * (compactDiagonalProfile4 L δ z : ℂ)
  have hf : Continuous f := wilsonEndpointRelativeProfile_continuous e hF
  have hg : Continuous g := continuous_const.mul (Complex.continuous_ofReal.comp (wilsonCompactDiagonalProfile4_continuous hδ))
  have hEq : wilsonEndpointRelativeProfile e (fun z ↦ F z + a * wilsonFullHeatDiagonal δ z) =
      fun z ↦ f z + g z := by
    funext z
    change f z + a * (wilsonEndpointRelativeProfile e (wilsonFullHeatDiagonal δ)) z = _
    rw [wilsonFullHeatDiagonal_relative_ofEquiv e δ]
  unfold wilsonProjectedEndpointNorm
  rw [hEq, wilsonRelativeZeroMass_add δ (hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
    (hg.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))]
  have hG : wilsonRelativeZeroMass δ g = 0 := wilsonRelativeZeroMass_diagonal n hδ a
  simp only [hG, Pi.zero_apply, add_zero]
  rfl

set_option maxHeartbeats 850000 in
theorem wilsonUV_mean_projected_entry_le (p : ℕ) {δ : ℝ} (hδ : 0 < δ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {L ε : ℝ} [Fact (0 < L)] [Fact (0 < L/ε)] (hε : 0 < ε)
      (e : Fin 2 ≃ Fin 1 × Bool) {F : (Fin 1 × Bool → PAMTorus L) → ℂ}
      {F' : (Fin 1 × Bool → PAMTorus (L/ε)) → ℂ},
      Continuous F → Continuous F' → (∀ a z, F (fun j ↦ a + z j) = F z) →
      (∀ z, F (torusUVDilation L ε ∘ z) = (ε : ℂ)⁻¹ ^ 6 * F' z) → ∀ q : ℂ,
      aritySpatialScale ε 1 * wilsonProjectedEndpointNorm e ε p (δ * ε^2) F ≤ ENNReal.ofReal C *
        endpointAnchoredNorm 1 p (fun z ↦ F' z + ((ε:ℂ)^2*q) * wilsonFullHeatDiagonal δ z) := by
  obtain ⟨C,hC,hQ⟩ := wilsonEndpointRelativeZeroMass_anchoredNorm_le p hδ 1
  refine ⟨C,hC,?_⟩
  intro L ε _ _ hε e F F' hF hF' hFS hScale q
  let G (z : Fin 1 × Bool → PAMTorus L) := F z + q * wilsonFullHeatDiagonal (δ * ε^2) z
  let G' (z : Fin 1 × Bool → PAMTorus (L/ε)) := F' z + ((ε:ℂ)^2*q) * wilsonFullHeatDiagonal δ z
  have hτ : 0 < δ * ε^2 := mul_pos hδ (sq_pos_of_pos hε)
  have hG : Continuous G := hF.add (continuous_const.mul (wilsonFullHeatDiagonal_continuous hτ))
  have hG' : Continuous G' := hF'.add (continuous_const.mul (wilsonFullHeatDiagonal_continuous hδ))
  have hGS (a : PAMTorus L) (z : Fin 1 × Bool → PAMTorus L) : G (fun j ↦ a + z j) = G z := by
    simp only [G,hFS,wilsonFullHeatDiagonal_stationary]
  have hGG (z : Fin 1 × Bool → PAMTorus (L/ε)) :
      G (torusUVDilation L ε ∘ z) = (ε : ℂ)⁻¹ ^ 6 * G' z := by
    simp only [G,G',hScale,wilsonFullHeatDiagonal_mean_uvDilation hε hδ]
    field_simp [Complex.ofReal_ne_zero.mpr hε.ne']
    ring
  have hNorm := endpointAnchoredNorm_uvDilation hε p hG.measurable hG'.measurable hGG
  have hProj := hQ (n := 1) le_rfl (L := L) (r := ε) hε (J := Fin 1 × Bool) e G hG hGS
  rw [← wilsonProjectedEndpointNorm_add_diagonal e ε p hτ hF q]
  refine (mul_le_mul_left' hProj (aritySpatialScale ε 1)).trans ?_
  rw [mul_left_comm, hNorm, ← mul_assoc (aritySpatialScale ε 1), Fintype.card_prod, Fintype.card_fin,
    Fintype.card_bool, wilsonUVArityScaling hε (k := 1) (by decide), one_mul]

end PAM4D
