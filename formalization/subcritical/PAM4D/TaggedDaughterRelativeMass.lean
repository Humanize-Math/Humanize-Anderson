import PAM4D.TaggedUpwardPhysicalMass
import PAM4D.WilsonLocalMeanDecomposition

/-! The covariance mass used by a Wilson daughter does not depend on its anchor. -/

open Function MeasureTheory
open scoped Classical

noncomputable section
namespace PAM4D

variable {L : ℝ} [Fact (0 < L)]
local notation "T" => PAMTorus L

theorem taggedEndpointRelativeMass_eq_port {I : Type*} [Fintype I] {n : ℕ} (e : Fin (n+1) ≃ Option I)
    (F : (Option I → T) → ℂ) (hF : Continuous F)
    (hS : ∀ a z, F (fun i => a+z i) = F z) :
    (∫ z, wilsonEndpointRelativeProfile e F z) = ∫ z : I → T, F (unoptionEndpoints (z,0)) := by
  let k := taggedUnoptionEquiv4 (L := L) (I := I)
  let μ : Measure (I → T) := volume
  let ν : Measure T := volume
  letI : OpensMeasurableSpace (I → T) := inferInstanceAs (OpensMeasurableSpace (I → PAMTorus L))
  letI : SecondCountableTopology (I → T) := inferInstanceAs (SecondCountableTopology (I → PAMTorus L))
  letI : OpensMeasurableSpace ((I → T) × T) := inferInstanceAs (OpensMeasurableSpace ((I → PAMTorus L) × PAMTorus L))
  have hk : MeasurePreserving k (μ.prod ν) volume := taggedUnoptionMeasurePreserving4
  have hC : Continuous (fun z => F (k z)) := hF.comp continuous_unoptionEndpoints
  have hI : Integrable (fun z => F (k z)) (μ.prod ν) :=
    hC.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hM : (L^4:ℝ) • (∫ z, wilsonEndpointRelativeProfile e F z) =
      (L^4:ℝ) • (∫ z : I → T, F (unoptionEndpoints (z,0))) := by
    rw [wilsonEndpointRelativeMass_eq_global e F hF hS,← hk.integral_comp' F,integral_prod_symm _ hI]
    change (∫ a : T, ∫ z : I → T, F (unoptionEndpoints (z,a))) = _
    simp_rw [taggedStationaryFiberMass4 F hS]
    rw [integral_const, Measure.real, torusVolume4, ENNReal.toReal_ofReal (by positivity)]
  exact (smul_right_injective ℂ (pow_ne_zero _ (Fact.out : 0 < L).ne')) hM

end PAM4D
