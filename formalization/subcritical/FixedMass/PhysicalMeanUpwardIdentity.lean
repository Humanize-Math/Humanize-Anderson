import FixedMass.PhysicalGeneratorSplit
import FixedMass.PhysicalMeanUpwardMass
import FixedMass.PhysicalHeatCumulantContinuous
import PAM4D.TaggedActualMeanSourceMass

/-! Identification of the physical covariance-to-mean source with the
anchored covariance used in the mean zero-mode equation. -/

open Function MeasureTheory PAM4D
open scoped FixedMass Classical

noncomputable section
namespace FixedMass

local instance : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

def physicalMeanUpwardOrder (i : Fin 1) :
    Option (Option {j : Fin 1 // j ∈ hierarchyRemaining i}) × Bool ≃ Fin 4 :=
  (upwardEndpointEquiv i).trans taggedMeanUpwardOrder4.symm

set_option maxHeartbeats 850000 in
theorem physicalUpwardCumulant_oneSlot_mass_eq {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsFiniteMeasure P] {m α r M : ℝ} (hα : 0 < α) (hα₁ : α < 1/2)
    (hr : 0 < r) (hM : 0 ≤ M) (V : Ω → UnitTorusOperator)
    (hV : ∀ f, Measurable (fun ω ↦ V ω f)) (hB : ∀ ω, ‖V ω‖ ≤ M) (i : Fin 1) :
    let ht := mul_pos hα (sq_pos_of_pos hr)
    let W := fun _ : Option (Option {j : Fin 1 // j ∈ hierarchyRemaining i}) ↦ V
    let C₂ := physicalHeatCumulant P ht W
    (∀ a x, C₂ ((a+·) ∘ x) = C₂ x) →
    (r^2 : ℝ) * (∫ x, endpointUpwardSource (physicalUpwardDaughter P ht V i)
      (physicalResidualConnector m α (r^2)) x) =
      physicalMeanUpwardMass m α r (physicalRelativeCumulant P ht W (physicalMeanUpwardOrder i)) := by
  intro ht W C₂ hS
  have hc : Continuous C₂ := continuous_physicalHeatCumulant_of_operator_bound P ht hM W
    (fun _ ↦ hV) (fun _ ↦ hB)
  let F := physicalUpwardDaughter P ht V i
  have hf : Continuous F := hc.comp (continuous_pi fun j ↦ continuous_apply (upwardEndpointEquiv i j))
  have hFS (a : UnitTorus) (z : Option (Option (Fin 1 × Bool)) → UnitTorus) :
      F (fun j ↦ a+z j) = F z := hS a (z ∘ upwardEndpointEquiv i)
  have hh := taggedEndpointUpwardSource4_short_mean (L := 1) hα₁ hr (m : ℂ) F hf hFS
  have he : taggedMixed22Head4 α r (m : ℂ) = physicalResidualConnector m α (r^2) :=
    (funext (physicalResidualConnector_eq_tagged m α r)).symm
  rw [he] at hh
  simpa only [one_pow,div_one,Complex.real_smul,taggedActualMeanUpwardMass4,physicalMeanUpwardMass,
    ← physicalResidualConnector_eq_tagged,physicalRelativeCumulant,physicalMeanUpwardOrder,
    physicalUpwardDaughter,F,W,wilsonEndpointRelativeProfile,Equiv.coe_trans,Function.comp_assoc] using hh

end FixedMass
