import FixedMass.PhysicalInverseGaussian
import FixedMass.PhysicalTruncation
import FixedMass.ScreeningPhysicalPath

/-! The terminal response conditions on the actual Gaussian orthogonal
remainder and preserves the same white-noise constant mode. -/

open Filter Function MeasureTheory PAM4D ProbabilityTheory Set
open scoped BigOperators ENNReal InnerProductSpace

namespace FixedMass
noncomputable section

local instance physicalScreeningGaussianLaw_unitPeriod : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}

def unitTorusMollifiedResidual (φ : UnitTorusMollifier) (W : WhiteNoiseLaw (volume : Measure UnitTorus) P)
    (ε : ℝ) (ω : Ω) : C(UnitTorus, ℂ) :=
  φ.sample W ε ω - ContinuousMap.const UnitTorus (W.evaluate (torusConstantNoiseTest 1) ω : ℂ)

theorem measurable_unitTorusMollifiedResidual (φ : UnitTorusMollifier)
    (W : WhiteNoiseLaw (volume : Measure UnitTorus) P) (ε : ℝ) :
    Measurable (unitTorusMollifiedResidual φ W ε) :=
  (φ.measurable_sample W ε).sub
    (continuous_unitTorusConstantNoise.measurable.comp (W.measurable_evaluate _))

theorem unitTorusMollifiedResidual_add_constant (φ : UnitTorusMollifier)
    (W : WhiteNoiseLaw (volume : Measure UnitTorus) P) (ε : ℝ) (ω : Ω) :
    unitTorusMollifiedResidual φ W ε ω + ContinuousMap.const UnitTorus (W.evaluate (torusConstantNoiseTest 1) ω : ℂ) =
      φ.sample W ε ω := sub_add_cancel _ _

theorem measurePreserving_unitTorusMollifiedResidual_constant [IsProbabilityMeasure P] (φ : UnitTorusMollifier)
    (W : WhiteNoiseLaw (volume : Measure UnitTorus) P) {ε : ℝ} (hε : 0 < ε) :
    MeasurePreserving (fun ω ↦ (unitTorusMollifiedResidual φ W ε ω, W.evaluate (torusConstantNoiseTest 1) ω))
      P ((P.map (unitTorusMollifiedResidual φ W ε)).prod (gaussianReal 0 1)) := by
  let c := torusConstantNoiseTest 1
  let ξ₀ := unitTorusMollifiedResidual φ W ε
  let test (x : UnitTorus) := microscopicNoiseTest hε φ.radius_nonneg φ.smooth.continuous.measurable φ.support φ.bounded x
  have hc : ‖c‖ = 1 := by
    have h := torusConstantNoiseTest_inner_self (L := 1)
    change ⟪c,c⟫_ℝ = 1 at h
    rw [real_inner_self_eq_norm_sq] at h
    nlinarith [norm_nonneg c]
  have hVer (x : UnitTorus) : (fun ω ↦ ξ₀ ω x) =ᵐ[P] fun ω ↦ (W.evaluate (test x - c) ω : ℂ) := by
    filter_upwards [φ.sample_ae W hε x, W.ae_evaluate_sub (test x) c] with ω hx hs
    change (φ.sample W ε ω) x = (W.evaluate (test x) ω : ℂ) at hx
    simp only [ξ₀, unitTorusMollifiedResidual, ContinuousMap.sub_apply, ContinuousMap.const_apply, hx,
      ← Complex.ofReal_sub]
    exact congrArg Complex.ofReal hs
  have hOrth (x : UnitTorus) : ⟪test x - c,c⟫_ℝ = 0 := by
    have hTc : ⟪test x,c⟫_ℝ = 1 := (real_inner_comm _ _).trans
      (unitTorusConstant_inner_microscopicNoiseTest hε φ.radius_nonneg (φ.smooth.of_le (by simp))
        φ.support φ.bounded φ.mass x)
    rw [inner_sub_left, hTc, real_inner_self_eq_norm_sq, hc, one_pow, sub_self]
  have hMeas := measurable_unitTorusMollifiedResidual φ W ε
  refine ⟨hMeas.prodMk (W.measurable_evaluate c), ?_⟩
  have h := whiteNoise_orthogonal_continuous_prod W c (fun x ↦ test x - c) ξ₀ hMeas hVer hOrth
  rw [whiteNoise_eval_unitLaw W c hc, uvNormalMeasure_eq_gaussian] at h
  exact h

/-- Splitting the physical noise into its independent Gaussian coordinates
preserves the candidate schedule on the same product experiment. -/
theorem measurePreserving_physicalScreening_gaussianCoordinates [IsProbabilityMeasure P]
    (φ : UnitTorusMollifier) (W : WhiteNoiseLaw (volume : Measure UnitTorus) P) {ε : ℝ} (hε : 0 < ε)
    (L : ℝ) {n : ℕ} (q : Fin n → ScreeningRadius) :
    MeasurePreserving
      (fun p : Ω × (Fin n → UnitTorusCandidate) ↦
        ((unitTorusMollifiedResidual φ W ε p.1, W.evaluate (torusConstantNoiseTest 1) p.1), p.2))
      (physicalScreeningProductLaw P L q)
      (physicalScreeningProductLaw ((P.map (unitTorusMollifiedResidual φ W ε)).prod (gaussianReal 0 1)) L q) := by
  let ν := Measure.pi fun i : Fin n ↦ poissonCandidates unitTorusMarkedCentreLaw ((q i).poissonRate L)
  let F (ω : Ω) := (unitTorusMollifiedResidual φ W ε ω, W.evaluate (torusConstantNoiseTest 1) ω)
  have h := measurePreserving_unitTorusMollifiedResidual_constant φ W hε
  have hM : Measurable F := h.measurable
  change MeasurePreserving (Prod.map F id) (P.prod ν)
    (((P.map (unitTorusMollifiedResidual φ W ε)).prod (gaussianReal 0 1)).prod ν)
  exact ⟨hM.prodMap measurable_id, by
    rw [← Measure.map_prod_map _ _ hM measurable_id, Measure.map_id, h.map_eq]⟩

end
end FixedMass
