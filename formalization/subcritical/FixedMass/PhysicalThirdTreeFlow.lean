import FixedMass.PhysicalThirdTree
import FixedMass.LogScaleFlow
import PAM4D.TaggedThirdPrincipalDuhamel

/-! The free three-slot tree evaluated at a fixed output heat time.
Its derivative differentiates the raw free propagator. -/

open Filter Function MeasureTheory PAM4D Set
open scoped ENNReal FixedMass Classical

noncomputable section
namespace FixedMass

local instance : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

def physicalThirdTreeAtHeat (t τ : ℝ) (z : Fin 5 → UnitTorus) : ℂ :=
  ∑ q : Fin 3, (
    compactRelativeMeasureSmoothing4 1 t (taggedFreeThirdRaw4 τ q false) (fun _ ↦ 1) z +
      compactRelativeMeasureSmoothing4 1 t (taggedFreeThirdRaw4 τ q true) (fun _ ↦ 1) z)

def physicalThirdTreeDerivativeAtHeat (t τ : ℝ) (z : Fin 5 → UnitTorus) : ℂ :=
  ∑ q : Fin 3, (
    compactRelativeMeasureSmoothing4 1 t (taggedFreeThirdRawDerivative4 τ q false) (fun _ ↦ 1) z +
      compactRelativeMeasureSmoothing4 1 t (taggedFreeThirdRawDerivative4 τ q true) (fun _ ↦ 1) z)

theorem physicalThirdTreeAtHeat_sameScale (α r : ℝ) :
    physicalThirdTreeAtHeat (α*r^2) (r^2) = physicalThirdTreeProfile α r := rfl

set_option maxHeartbeats 850000 in
theorem physicalThirdTreeAtHeat_hasDerivAt {r₀ t : ℝ} (hr : 0 < r₀) (ht : 0 < t)
    (s : ℝ) (z : Fin 5 → UnitTorus) :
    HasDerivAt (fun u ↦ physicalThirdTreeAtHeat t (cutoffTime r₀ u) z)
      (physicalThirdTreeDerivativeAtHeat t (cutoffTime r₀ s) z) s := by
  let ψ (x : Fin 5 → UnitTorus) : ℂ := compactDiagonalProfile4 1 t (z-x)
  have hψ : Measurable ψ := (Complex.continuous_ofReal.measurable.comp
    (compactDiagonalProfile4_measurable 1 t)).comp (measurable_const.sub measurable_id)
  obtain ⟨B,hB⟩ := compactDiagonalProfile4_bounded (n := 5) 1 ht
  have hψb (x : Fin 5 → UnitTorus) : ‖ψ x‖ ≤ B := hB (z-x)
  have h (q : Fin 3) (flip : Bool) := taggedFreeThirdRaw4_test_hasDerivAt (L := 1) hr s q flip ψ hψ hψb
  have hq (q : Fin 3) := (h q false).add (h q true)
  have hSum := HasDerivAt.sum (u := (Finset.univ : Finset (Fin 3))) fun q _ ↦ hq q
  simpa only [physicalThirdTreeAtHeat,physicalThirdTreeDerivativeAtHeat,compactRelativeMeasureSmoothing4,
    taggedHeatClock,cutoffTime,ψ,mul_one] using hSum

theorem physicalThirdTreeAtHeat_mul_hasDerivAt {r₀ t s : ℝ} (hr : 0 < r₀) (ht : 0 < t)
    (z : Fin 5 → UnitTorus) {a : ℝ → ℂ} {a' : ℂ} (ha : HasDerivAt a a' s) :
    HasDerivAt (fun u ↦ a u*physicalThirdTreeAtHeat t (cutoffTime r₀ u) z)
      (a'*physicalThirdTreeAtHeat t (cutoffTime r₀ s) z +
        a s*physicalThirdTreeDerivativeAtHeat t (cutoffTime r₀ s) z) s :=
  ha.mul (physicalThirdTreeAtHeat_hasDerivAt hr ht s z)

end FixedMass

