import FixedMass.PhysicalCumulantValidMarks
import FixedMass.PhysicalArityProfile
import FixedMass.PhysicalHeatCumulantMass
import FixedMass.PhysicalThirdDefectIntervalSource

/-! Physical arity profiles and their masses keep their values under the
valid-mark representative of the screened experiment. -/

open Function MeasureTheory PAM4D
open scoped FixedMass Classical

noncomputable section
namespace FixedMass

local instance physicalArityProfileValidMarksUnitFact : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

section
variable {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
  (L : ℝ) {n : ℕ} (Q : Fin n → ScreeningRadius) {m r₀ t : ℝ}
  (hm : 0 < m) (ht : 0 < t) (U : ScreeningPotentialSection Ω) (s : ℝ)

theorem physicalRelativeCumulant_validEffectivePath {k n' : ℕ} (e : Fin k × Bool ≃ Fin (n'+1)) :
    physicalRelativeCumulant (physicalScreeningProductLaw P L Q) ht
      (fun _ : Fin k ↦ ordinaryEffectivePath hm r₀ (physicalScreeningValidOnProduct hm U Q).operator s) e =
    physicalRelativeCumulant (physicalScreeningProductLaw P L Q) ht
      (fun _ : Fin k ↦ ordinaryEffectivePath hm r₀ (physicalScreeningOnProduct m hm U Q).operator s) e := by
  funext z
  exact congrFun (physicalHeatCumulant_validEffectivePath (I := Fin k) P L Q (r₀ := r₀) hm ht U s)
    (Fin.cons 0 z ∘ e)

theorem physicalArityFullMass_validEffectivePath (k : ℕ) :
    physicalArityFullMass (physicalScreeningProductLaw P L Q) ht
      (ordinaryEffectivePath hm r₀ (physicalScreeningValidOnProduct hm U Q).operator s) k =
    physicalArityFullMass (physicalScreeningProductLaw P L Q) ht
      (ordinaryEffectivePath hm r₀ (physicalScreeningOnProduct m hm U Q).operator s) k := by
  unfold physicalArityFullMass
  rw [physicalHeatCumulant_validEffectivePath (I := Fin k) P L Q (r₀ := r₀) hm ht U s]

theorem physicalArityProfile_validEffectivePath (r : ℝ) (p k : ℕ) :
    physicalArityProfile (physicalScreeningProductLaw P L Q) ht
      (ordinaryEffectivePath hm r₀ (physicalScreeningValidOnProduct hm U Q).operator s) r p k =
    physicalArityProfile (physicalScreeningProductLaw P L Q) ht
      (ordinaryEffectivePath hm r₀ (physicalScreeningOnProduct m hm U Q).operator s) r p k := by
  unfold physicalArityProfile
  rw [physicalHeatCumulant_validEffectivePath (I := Fin k) P L Q (r₀ := r₀) hm ht U s]

theorem physicalThirdDefectAtHeat_validEffectivePath :
    physicalThirdDefectAtHeat (physicalScreeningProductLaw P L Q) (r₀ := r₀) hm ht
      (physicalScreeningValidOnProduct hm U Q).operator s =
    physicalThirdDefectAtHeat (physicalScreeningProductLaw P L Q) (r₀ := r₀) hm ht
      (physicalScreeningOnProduct m hm U Q).operator s := by
  funext z
  dsimp only [physicalThirdDefectAtHeat]
  rw [physicalRelativeCumulant_validEffectivePath P L Q hm ht U s,
    physicalArityFullMass_validEffectivePath P L Q hm ht U s]

end
end FixedMass
