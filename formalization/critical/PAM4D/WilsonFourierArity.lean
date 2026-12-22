import PAM4D.WilsonTestedFourierCumulant
import PAM4D.WilsonOperatorExteriorHeat
import PAM4D.TestedStationaryCumulant

/-! The volume-normalized Fourier test of an actual endpoint cumulant. -/

open Function MeasureTheory Finset Polynomial
open scoped BigOperators ENNReal Classical ContinuousMap Polynomial

noncomputable section
namespace PAM4D

variable {Ω V : Type*} [MeasurableSpace Ω] [Fintype V] {P : Measure Ω} [IsProbabilityMeasure P]
  {L : ℝ} [Fact (0 < L)]
local notation "T" => PAMTorus L

def wilsonCutoffFourierCumulant (P : Measure Ω) (u m : V → ℂ) (hu : ∀ i, ‖u i‖ = 1) (huRe : ∀ i, 0 < (u i).re)
    (G Q : V → ℂ[X]) (M n : V → ℕ) (s : V → ℝ) (A : Ω → C(T,ℂ)) (k l : V → Grid 4) : ℂ :=
  uvOrderedCumulant P (fun i ω => ∫ x, compactTorusCharacter L (k i) x *
    (((finiteVertex (M i+1) (uvBoundedPotential (A ω) (G i) (Q i))
      (C (angledConvolutionPath4 L (hu i) (huRe i) (m i) (s i)))).coeff (n i)) (taggedStochasticCharacter4 L (l i))) x)

def wilsonCutoffFourierDensity (P : Measure Ω) (u m : V → ℂ) (hu : ∀ i, ‖u i‖ = 1) (huRe : ∀ i, 0 < (u i).re)
    (G Q : V → ℂ[X]) (M n : V → ℕ) {t : ℝ} (ht : 0 < t) (s : V → ℝ) (A : Ω → C(T,ℂ))
    (x : V × Bool → T) : ℂ :=
  uvOrderedCumulant P (fun i ω => wilsonSmoothedVertexEndpoint (hu i) (huRe i) (m i) (G i) (Q i)
    (M i) (n i) ht (s i) (A ω) (x (i,false)) (x (i,true)))

def wilsonExteriorFourierModes (k l : V → Grid 4) (e : V × Bool) : Grid 4 := if e.2 then l e.1 else k e.1

set_option maxHeartbeats 1300000 in
theorem wilsonCutoffFourierDensity_test (u m : V → ℂ) (hu : ∀ i, ‖u i‖ = 1) (huRe : ∀ i, 0 < (u i).re)
    (G Q : V → ℂ[X]) (M n : V → ℕ) (hn : ∀ i, n i ≤ M i) {t : ℝ} (ht : 0 < t)
    (s : V → ℝ) (A : Ω → C(T,ℂ)) (hA : StronglyMeasurable A)
    (hMom : ∀ d : ℕ, Integrable (fun ω => (1 + ‖A ω‖)^d) P) (k l : V → Grid 4) :
    stationaryEndpointFourier (wilsonExteriorFourierModes k l)
      (wilsonCutoffFourierDensity P u m hu huRe G Q M n ht s A) =
      (∏ i, wilsonExteriorHeatMultiplier L t (k i) * wilsonExteriorHeatMultiplier L t (l i)) *
        wilsonCutoffFourierCumulant P u m hu huRe G Q M n s A k l := by
  let e := wilsonExteriorPairing (V := V) (X := T)
  let Y (x : V × Bool → T) := (∏ i, compactTorusCharacter L (wilsonExteriorFourierModes k l i) (x i)) *
    wilsonCutoffFourierDensity P u m hu huRe G Q M n ht s A x
  change (∫ x, Y x) = _
  rw [← wilsonExteriorPairing_volume_preserving.integral_comp' Y]
  have h := wilsonEndpointFourier_integral_cumulant (P := P) u m hu huRe G Q M n hn ht s A hA hMom k l
  refine (integral_congr_ae (.of_forall fun x => ?_)).trans h
  unfold Y wilsonCutoffFourierDensity
  rw [Fintype.prod_prod_type]
  congr 1
  apply prod_congr rfl
  intro i _
  simp only [Fintype.prod_bool, wilsonExteriorFourierModes, Bool.false_eq_true, if_false, if_true]
  change compactTorusCharacter L (l i) (x i).2 * compactTorusCharacter L (k i) (x i).1 =
    compactTorusCharacter L (k i) (x i).1 * compactTorusCharacter L (l i) (x i).2
  exact mul_comm _ _

/-- Each actual mixed Fourier cumulant pays the anchored relative mass,
one Haar translation volume, and the explicit exterior smoothing factors. -/
theorem wilsonCutoffFourierCumulant_enorm_le (u m : V → ℂ) (hu : ∀ i, ‖u i‖ = 1) (huRe : ∀ i, 0 < (u i).re)
    (G Q : V → ℂ[X]) (M n : V → ℕ) (hn : ∀ i, n i ≤ M i) {t : ℝ} (ht : 0 < t)
    (s : V → ℝ) (A : Ω → C(T,ℂ)) (hA : StronglyMeasurable A)
    (hMom : ∀ d : ℕ, Integrable (fun ω => (1 + ‖A ω‖)^d) P) (k l : V → Grid 4) {r : ℝ} (hr : 0 < r)
    (p : ℕ) (e : V × Bool)
    (hC : Continuous (wilsonCutoffFourierDensity P u m hu huRe G Q M n ht s A))
    (hS : ∀ a z, (wilsonCutoffFourierDensity P u m hu huRe G Q M n ht s A) (fun i => a+z i) =
      wilsonCutoffFourierDensity P u m hu huRe G Q M n ht s A z) :
    let c := ∏ i, wilsonExteriorHeatMultiplier L t (k i) * wilsonExteriorHeatMultiplier L t (l i)
    ‖wilsonCutoffFourierCumulant P u m hu huRe G Q M n s A k l‖ₑ ≤
      ‖c‖ₑ⁻¹ * (endpointAnchoredNorm r p (wilsonCutoffFourierDensity P u m hu huRe G Q M n ht s A) *
        ENNReal.ofReal (L^4)) := by
  intro c
  let D := wilsonCutoffFourierDensity P u m hu huRe G Q M n ht s A
  have hc : c ≠ 0 := Finset.prod_ne_zero_iff.mpr (fun i _ => mul_ne_zero
    (wilsonExteriorHeatMultiplier_ne_zero L t (k i)) (wilsonExteriorHeatMultiplier_ne_zero L t (l i)))
  have he := wilsonCutoffFourierDensity_test (P := P) u m hu huRe G Q M n hn ht s A hA hMom k l
  have hB := stationaryEndpointFourier_norm_le (wilsonExteriorFourierModes k l) D hC.measurable
    (hC.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)) hS e r
  rw [show D = wilsonCutoffFourierDensity P u m hu huRe G Q M n ht s A from rfl, he,
    ofReal_norm_eq_enorm,enorm_mul] at hB
  have hb₀ : ‖c‖ₑ ≠ 0 := fun h0 => hc (enorm_eq_zero.mp h0)
  have hb₁ : ‖c‖ₑ ≠ ⊤ := enorm_ne_top
  calc
    _ = ‖c‖ₑ⁻¹ * (‖c‖ₑ * ‖wilsonCutoffFourierCumulant P u m hu huRe G Q M n s A k l‖ₑ) := by
      rw [← mul_assoc,ENNReal.inv_mul_cancel hb₀ hb₁,one_mul]
    _ ≤ _ := mul_le_mul_left' (hB.trans (mul_le_mul_right' (endpointAnchoredNorm_drop_weight hr p D) _)) _

end PAM4D
