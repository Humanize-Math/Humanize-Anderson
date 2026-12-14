import FixedMass.PhysicalGeneratorSplit
import FixedMass.PhysicalThirdTree
import FixedMass.PhysicalHeatCumulantContinuous
import PAM4D.TaggedUpwardPhysicalMass

/-! The upward term of the true covariance generator has exactly
the two contracted internal endpoints in the paper's relative order. -/

open Filter Function MeasureTheory PAM4D Set
open scoped ENNReal FixedMass Classical

noncomputable section
namespace FixedMass

local instance : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

def physicalThirdUpwardOrder (i : Fin 2) :
    Option (Option {j : Fin 2 // j ∈ hierarchyRemaining i}) × Bool ≃ Fin 6 :=
  (upwardEndpointEquiv i).trans (taggedUpwardEndpointOrder4 i).symm

set_option maxHeartbeats 850000 in
theorem physicalUpwardCumulant_twoSlot_mass_eq {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsFiniteMeasure P] {m α r M : ℝ} (hα : 0 < α) (hα₁ : α < 1/2)
    (hr : 0 < r) (hM : 0 ≤ M) (V : Ω → UnitTorusOperator)
    (hV : ∀ f, Measurable (fun ω ↦ V ω f)) (hB : ∀ ω, ‖V ω‖ ≤ M) (i : Fin 2) :
    let ht := mul_pos hα (sq_pos_of_pos hr)
    let W := fun _ : Option (Option {j : Fin 2 // j ∈ hierarchyRemaining i}) ↦ V
    let C₃ := physicalHeatCumulant P ht W
    (∀ a x, C₃ ((a+·) ∘ x) = C₃ x) →
    (∫ x, endpointUpwardSource (physicalUpwardDaughter P ht V i) (physicalResidualConnector m α (r^2)) x) =
      physicalThirdUpwardMass m α r (physicalRelativeCumulant P ht W (physicalThirdUpwardOrder i)) := by
  intro ht W C₃ hS
  have hc : Continuous C₃ := continuous_physicalHeatCumulant_of_operator_bound P ht hM W
    (fun _ ↦ hV) (fun _ ↦ hB)
  let F := physicalUpwardDaughter P ht V i
  have hf : Continuous F := hc.comp (continuous_pi fun j ↦ continuous_apply (upwardEndpointEquiv i j))
  have hFS (a : UnitTorus) (z : Option (Option (Fin 2 × Bool)) → UnitTorus) :
      F (fun j ↦ a+z j) = F z := hS a (z ∘ upwardEndpointEquiv i)
  let H := physicalResidualConnector m α (r^2)
  have hH : Continuous H := by
    unfold H physicalResidualConnector
    exact continuous_const.mul (Complex.continuous_ofReal.comp
      (uvCompactTorusHeat4_continuous (smoothingResidualTime_pos hα₁ (sq_pos_of_pos hr))))
  have h := taggedEndpointUpwardSource4_anchored (L := 1) i F H hf hH hFS
  simpa only [one_pow,one_smul,physicalThirdUpwardMass,physicalRelativeCumulant,physicalThirdUpwardOrder,
    physicalUpwardDaughter,F,H,Equiv.trans_apply,Function.comp_assoc] using h

end FixedMass

