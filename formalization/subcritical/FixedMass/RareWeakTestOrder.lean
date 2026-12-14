import FixedMass.RareApproximateIdentity

/-! Order against actual nonnegative compact tests implies almost
everywhere order for locally integrable functions. -/

open Filter Function MeasureTheory PAM4D Set TopologicalSpace
open scoped BigOperators ContDiff ENNReal Topology

noncomputable section
namespace FixedMass

set_option maxHeartbeats 450000

theorem ae_le_of_rareWeakTests {f g : Coordinates 4 → ℝ}
    (hF : LocallyIntegrable f volume) (hG : LocallyIntegrable g volume)
    (hTest : ∀ k : RareWeakPDETest, (∀ x, 0 ≤ k.value x) →
      (∫ x,f x*k.value x) ≤ ∫ x,g x*k.value x) : f ≤ᵐ[(volume : Measure (Coordinates 4))] g := by
  have hLe (n : ℕ) (x : Coordinates 4) :
      rareMollify (rareMollifier n) f x ≤ rareMollify (rareMollifier n) g x := by
    let k := rareMollifierTest (rareMollifier n) (rareMollifier_contDiff n) (rareMollifier_hasCompactSupport n) x
    exact hTest k (fun y => rareMollifier_nonneg n (x-y))
  filter_upwards [rareMollify_ae_tendsto f hF,rareMollify_ae_tendsto g hG] with x hx hy
  exact le_of_tendsto_of_tendsto' hx hy (fun n => hLe n x)

end FixedMass
