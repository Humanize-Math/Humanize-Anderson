import FixedMass.PhysicalMarkedMixedIntervalSource
import FixedMass.PhysicalCumulantValidMarks

/-! Passing from the everywhere-valid representative back to the
physical Gaussian--Poisson law in the exact marked response quantities. -/

open Function MeasureTheory PAM4D Set
open scoped FixedMass Classical

noncomputable section
namespace FixedMass

local instance : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

theorem physicalMarkedClockMass_valid_eq_raw {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {m r₀ : ℝ} (hm : 0 < m)
    {n : ℕ} (L : ℝ) (U : ScreeningPotentialSection Ω) (q : Fin n → ScreeningRadius) (s : ℝ) :
    let μ := physicalScreeningProductLaw P L q
    physicalMarkedClockMass μ (r₀ := r₀) hm (physicalScreeningValidOnProduct hm U q).operator s =
      physicalMarkedClockMass μ (r₀ := r₀) hm (physicalScreeningOnProduct m hm U q).operator s := by
  intro μ
  unfold physicalMarkedClockMass
  apply integral_congr_ae
  filter_upwards [ae_validScreeningSample_eq P L q] with p hp
  rw [physicalScreeningValidOnProduct_operator,hp,id_eq]

set_option maxHeartbeats 1300000 in
theorem physicalMarkedMixedClockDefect_valid_eq_raw {Ω : Type} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {m r₀ t : ℝ} (hm : 0 < m) (ht : 0 < t)
    {n : ℕ} (L : ℝ) (U : ScreeningPotentialSection Ω) (q : Fin n → ScreeningRadius) (s : ℝ) :
    let μ := physicalScreeningProductLaw P L q
    physicalMarkedMixedClockDefect (r₀ := r₀) μ hm ht (physicalScreeningValidOnProduct hm U q).operator s =
      physicalMarkedMixedClockDefect (r₀ := r₀) μ hm ht (physicalScreeningOnProduct m hm U q).operator s := by
  intro μ
  let A := physicalScreeningValidOnProduct hm U q
  let A' := physicalScreeningOnProduct m hm U q
  let V := ordinaryEffectivePath hm r₀ A.operator s
  let V' := ordinaryEffectivePath hm r₀ A'.operator s
  let J := physicalMarkedEffectiveSlots (0:Fin 2) hm r₀ A.operator s
  let J' := physicalMarkedEffectiveSlots (0:Fin 2) hm r₀ A'.operator s
  have hA (ω) : A.operator ω = A'.operator (validScreeningSample ω) :=
    physicalScreeningValidOnProduct_operator hm U q ω
  have hJ (i : Fin 2) : J i =ᵐ[μ] J' i := by
    filter_upwards [ae_validScreeningSample_eq P L q] with p hp
    have h : A.operator p = A'.operator p := by simpa only [hp,id_eq] using hA p
    by_cases hi : i=0
    · simp only [J,J',physicalMarkedEffectiveSlots,if_pos hi,h]
    · simp only [J,J',physicalMarkedEffectiveSlots,if_neg hi,ordinaryEffectivePath,h]
  have hC : physicalRelativeCumulant μ ht J coarseCovarianceOrder =
      physicalRelativeCumulant μ ht J' coarseCovarianceOrder := by
    funext z
    exact congrFun (physicalHeatCumulant_congr_ae μ ht J J' hJ) (Fin.cons 0 z ∘ coarseCovarianceOrder)
  have hb : physicalArityFullMass μ ht V 2 = physicalArityFullMass μ ht V' 2 := by
    unfold physicalArityFullMass
    rw [physicalHeatCumulant_validEffectivePath (I := Fin 2) P L q (r₀ := r₀) hm ht U s]
  have hj := physicalMarkedClockMass_valid_eq_raw (P := P) (r₀ := r₀) hm L U q s
  funext z
  change physicalRelativeCumulant μ ht J coarseCovarianceOrder z-
      physicalArityFullMass μ ht V 2*physicalMarkedClockMass μ hm A.operator s*
        physicalMarkedMixedTreeFixedHeat true t (cutoffTime r₀ s) z =
    physicalRelativeCumulant μ ht J' coarseCovarianceOrder z-
      physicalArityFullMass μ ht V' 2*physicalMarkedClockMass μ hm A'.operator s*
        physicalMarkedMixedTreeFixedHeat true t (cutoffTime r₀ s) z
  rw [hC,hb,hj]

end FixedMass
