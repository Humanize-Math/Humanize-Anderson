import PAM4D.TaggedAnchoredAttachments
import PAM4D.HeatPathRegularity

/-!
# Tested derivative of the anchored third-cumulant heat profile
-/

open Filter MeasureTheory Set
open scoped NNReal

noncomputable section

namespace PAM4D

variable {L : ℝ} [Fact (0 < L)]

/-- Heat time on the logarithmic scale. -/
def taggedHeatClock (ε t : ℝ) : ℝ := ε ^ 2 * Real.exp (2 * t)

theorem taggedHeatClock_pos {ε : ℝ} (hε : 0 < ε) (t : ℝ) : 0 < taggedHeatClock ε t := by
  unfold taggedHeatClock
  positivity

theorem taggedHeatClock_hasDerivAt (ε t : ℝ) :
    HasDerivAt (taggedHeatClock ε) (2 * taggedHeatClock ε t) t := by
  unfold taggedHeatClock
  have h := ((((hasDerivAt_id t).const_mul 2).exp).const_mul (ε ^ 2))
  convert h using 1
  simp only [id_eq, mul_one]
  ring

/-- One placement of the raw free profile at heat time `s`. -/
def taggedFreeThirdRaw4 (s : ℝ) (q : Fin 3) (flip : Bool) : Measure (Fin 5 → PAMTorus L) :=
  taggedThirdAnchoredRawMeasure4 (fun d => (taggedFreePropagator4 L s d).toNNReal) q flip

/-- The physical nonnegative heat density in the derivative of the raw
profile with respect to the logarithmic clock. -/
def taggedFreeThirdHeatDensity4 (s : ℝ) (d : PAMTorus L) : ℝ≥0 :=
  (2 * s * compactTorusHeat4 L s d).toNNReal

theorem taggedFreeThirdHeatDensity4_coe {s : ℝ} (hs : 0 ≤ s) (d : PAMTorus L) :
    (taggedFreeThirdHeatDensity4 s d : ℝ) = 2 * s * compactTorusHeat4 L s d :=
  Real.coe_toNNReal _ (mul_nonneg (by positivity) (periodHeat4Real_nonneg _ _ _))

/-- One placement of the raw derivative profile, as an anchored measure
with the same slot order as the undifferentiated profile. -/
def taggedFreeThirdRawDerivative4 (s : ℝ) (q : Fin 3) (flip : Bool) : Measure (Fin 5 → PAMTorus L) :=
  taggedThirdAnchoredRawMeasure4 (taggedFreeThirdHeatDensity4 s) q flip

theorem taggedFreeThirdRaw4_test (s : ℝ) (q : Fin 3) (flip : Bool)
    {ψ : (Fin 5 → PAMTorus L) → ℂ} (hψ : Measurable ψ) :
    (∫ z, ψ z ∂taggedFreeThirdRaw4 s q flip) =
      ∫ d, angledHeatPath4 L 1 0 s d * ψ (taggedThirdRelativePlacement d q flip) := by
  unfold taggedFreeThirdRaw4
  rw [taggedThirdAnchoredRawMeasure4_integral (taggedFreePropagator4_measurable L s).real_toNNReal q flip hψ]
  apply integral_congr_ae
  refine .of_forall fun d => ?_
  dsimp only
  rw [Real.coe_toNNReal _ (taggedFreePropagator4_real_nonneg L s d), angledHeatPath4_one]
  have h : (taggedFreePropagator4 L s d : ℂ) = heatPath4 L 0 s d := by
    simp [taggedFreePropagator4, heatPath4, heatPathIntegrand4, integral_complex_ofReal]
  change (taggedFreePropagator4 L s d : ℂ) * _ = _
  rw [h]

theorem taggedFreeThirdRawDerivative4_test {s : ℝ} (hs : 0 < s) (q : Fin 3) (flip : Bool)
    {ψ : (Fin 5 → PAMTorus L) → ℂ} (hψ : Measurable ψ) :
    (∫ z, ψ z ∂taggedFreeThirdRawDerivative4 s q flip) =
      (2 * s) • (∫ d, angledHeatPathIntegrand4 L 1 0 s d * ψ (taggedThirdRelativePlacement d q flip)) := by
  unfold taggedFreeThirdRawDerivative4
  have hK : Measurable (taggedFreeThirdHeatDensity4 (L := L) s) :=
    ((compactTorusHeat4_measurable L s).const_mul _).real_toNNReal
  rw [taggedThirdAnchoredRawMeasure4_integral hK q flip hψ, ← integral_smul]
  apply integral_congr_ae
  refine .of_forall fun d => ?_
  dsimp only
  rw [taggedFreeThirdHeatDensity4_coe hs.le, angledHeatPathIntegrand4, angledTorusHeat4_one L hs]
  simp only [zero_mul, neg_zero, Complex.exp_zero, mul_one, one_mul, mul_smul]
  rfl

/-- Weak logarithmic derivative of the actual unsmoothed measure. The
test is fixed while the physical heat path varies. -/
theorem taggedFreeThirdRaw4_test_hasDerivAt {ε : ℝ} (hε : 0 < ε) (t : ℝ)
    (q : Fin 3) (flip : Bool) (ψ : (Fin 5 → PAMTorus L) → ℂ) (hψ : Measurable ψ)
    {B : ℝ} (hB : ∀ z, ‖ψ z‖ ≤ B) :
    HasDerivAt (fun v => ∫ z, ψ z ∂taggedFreeThirdRaw4 (taggedHeatClock ε v) q flip)
      (∫ z, ψ z ∂taggedFreeThirdRawDerivative4 (taggedHeatClock ε t) q flip) t := by
  have hs := taggedHeatClock_pos hε t
  let φ (d : PAMTorus L) := ψ (taggedThirdRelativePlacement d q flip)
  have hφ : Measurable φ := hψ.comp (taggedThirdRelativePlacement_measurable q flip)
  have hpath := angledHeatPath_test_hasDerivAt L (u := 1) (by simp) (by simp) 0 hs φ hφ
    (fun d => hB (taggedThirdRelativePlacement d q flip))
  have h := hpath.scomp t (taggedHeatClock_hasDerivAt ε t)
  rw [taggedFreeThirdRawDerivative4_test hs q flip hψ]
  have hFun : (fun v => ∫ z, ψ z ∂taggedFreeThirdRaw4 (taggedHeatClock ε v) q flip) =
      (fun s => ∫ d, angledHeatPath4 L 1 0 s d * φ d) ∘ taggedHeatClock ε :=
    funext fun v => taggedFreeThirdRaw4_test (taggedHeatClock ε v) q flip hψ
  rw [hFun]
  exact h

/-- The actual diagonal attachment through the free heat connector is
the tested logarithmic derivative of the raw profile. -/
theorem taggedDiagonalBinaryAttachment4_test_hasDerivAt {ε : ℝ} (hε : 0 < ε) (t : ℝ)
    (q : Fin 3) (flip : Bool) (ψ : (Fin 5 → PAMTorus L) → ℂ) (hψ : Measurable ψ)
    {B : ℝ} (hB : ∀ z, ‖ψ z‖ ≤ B) :
    HasDerivAt (fun v => ∫ z, ψ z ∂taggedFreeThirdRaw4 (taggedHeatClock ε v) q flip)
      (∫ z, ψ z ∂taggedDiagonalBinaryAttachment4 (taggedFreeThirdHeatDensity4 (taggedHeatClock ε t)) q flip) t := by
  have hK : Measurable (taggedFreeThirdHeatDensity4 (L := L) (taggedHeatClock ε t)) :=
    ((compactTorusHeat4_measurable L _).const_mul _).real_toNNReal
  have hEven (d : PAMTorus L) : taggedFreeThirdHeatDensity4 (taggedHeatClock ε t) (-d) =
      taggedFreeThirdHeatDensity4 (taggedHeatClock ε t) d := by
    simp only [taggedFreeThirdHeatDensity4, compactTorusHeat4_even]
  rw [taggedDiagonalBinaryAttachment4_eq_raw _ hK hEven]
  exact taggedFreeThirdRaw4_test_hasDerivAt hε t q flip ψ hψ hB

/-- After testing, subtracting the changing scalar coefficient times the
raw profile cancels exactly its diagonal product contribution. -/
theorem taggedThirdRawProfile_subtraction {ε : ℝ} (hε : 0 < ε) (t : ℝ)
    (q : Fin 3) (flip : Bool) (ψ : (Fin 5 → PAMTorus L) → ℂ) (hψ : Measurable ψ)
    {B : ℝ} (hB : ∀ z, ‖ψ z‖ ≤ B) (m : ℂ) {a b C : ℝ → ℂ} {da db other : ℂ}
    (ha : HasDerivAt a da t) (hb : HasDerivAt b db t)
    (hC : HasDerivAt C (other + Complex.exp (-m * (taggedHeatClock ε t : ℂ)) * (a t * b t) *
      (∫ z, ψ z ∂taggedFreeThirdRawDerivative4 (taggedHeatClock ε t) q flip)) t) :
    HasDerivAt (fun v => C v - a v * b v * (∫ z, ψ z ∂taggedFreeThirdRaw4 (taggedHeatClock ε v) q flip))
      (other + (Complex.exp (-m * (taggedHeatClock ε t : ℂ)) - 1) * (a t * b t) *
        (∫ z, ψ z ∂taggedFreeThirdRawDerivative4 (taggedHeatClock ε t) q flip) -
        (da * b t + a t * db) * (∫ z, ψ z ∂taggedFreeThirdRaw4 (taggedHeatClock ε t) q flip)) t := by
  have h := hC.sub ((ha.mul hb).mul (taggedFreeThirdRaw4_test_hasDerivAt hε t q flip ψ hψ hB))
  convert h using 1
  ring

end PAM4D
