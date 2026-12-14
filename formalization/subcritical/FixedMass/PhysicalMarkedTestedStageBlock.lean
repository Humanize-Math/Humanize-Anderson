import FixedMass.PhysicalMarkedSameSampleLaw
import FixedMass.PhysicalMarkedTestedState

/-! One reached marked block consists of its open clock interval and
the actual next modification, measured on the common physical sample. -/

open Filter Function MeasureTheory PAM4D Set
open scoped FixedMass

noncomputable section
namespace FixedMass

local instance physicalMarkedTestedStageBlockUnitFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩

set_option maxHeartbeats 3200000 in
set_option maxRecDepth 3500 in
theorem measureReal_physicalMarkedTestedStageBlock_le
    {Ω I : Type*} [MeasurableSpace Ω] [Fintype I] {P : Measure Ω} [IsProbabilityMeasure P]
    {N : ℕ} {m δ α r₀ : ℝ} (hm : 0 < m) (hδ : 0 < δ) (hα : 0 < α) (hr₀ : 0 < r₀)
    (L a b : ℝ) (U : ScreeningPotentialSection Ω) (q : Fin N → ScreeningRadius) (i : Fin N)
    (hb : cutoffTime r₀ b = (q i).radius^2)
    (c : I → ℝ) (f k : I → C(UnitTorus, ℝ)) (s t : I → ℝ)
    (hs : ∀ l, α*cutoffTime r₀ b ≤ s l) (ht : ∀ l, α*cutoffTime r₀ b ≤ t l) (e₀ e₁ : ℝ) :
    let M := physicalScreeningProductLaw P L q
    let U₀ := physicalScreeningOnSchedulePrefix m hm U q (Nat.le_of_lt i.isLt)
    let U₁ := physicalScreeningOnSchedulePrefix m hm U q i.isLt
    let F := physicalMixedHeatTensorFunctional c f k s t
      (fun l => (mul_pos hα (cutoffTime_pos hr₀ b)).le.trans (hs l))
      (fun l => (mul_pos hα (cutoffTime_pos hr₀ b)).le.trans (ht l))
    let J (S : ScreeningPotentialSection (Ω × (Fin N → UnitTorusCandidate))) (v : ℝ) p :=
      effectiveMarked (cutoffGreenLog m hm r₀ v) (S.operator p)
    let q₀ := q ∘ Fin.castLE (Nat.le_of_lt i.isLt)
    let Upre := physicalScreeningOnProduct m hm U q₀
    let μ₀ := physicalScreeningProductLaw P L q₀
    let X₀ p := F (effectiveMarked (cutoffGreenLog m hm r₀ b) (Upre.operator p)) -
      F (effectiveMarked (cutoffGreenLog m hm r₀ a) (Upre.operator p))
    let q₁ := physicalStagePrefix q i
    let μ₁ := physicalScreeningProductLaw P L q₁
    let ρ := (q i).radius
    let hρ := (q i).radius_pos
    let Q := physicalMarkedLastJumpKernel hm hρ (mul_pos hα (sq_pos_of_pos hρ))
      (physicalScreeningPrefixSection m hm U q₁) (physicalScreeningOnProduct m hm U q₁)
    let X₁ := physicalKernelSourceCellPairing (fun z => (Q z).re)
      (physicalResidualTensorTest c f k s t (α*ρ^2)) univ
    (∀ᵐ p ∂M, physicalScreeningGapAt m hm (mul_pos hr₀ (Real.exp_pos a)) δ (U₀.operator p)) →
    (∀ᵐ p ∂M, physicalScreeningGapAt m hm (mul_pos hr₀ (Real.exp_pos b)) δ (U₀.operator p)) →
    (∀ᵐ p ∂M, physicalScreeningGapAt m hm (mul_pos hr₀ (Real.exp_pos b)) δ (U₁.operator p)) →
    M.real {p | e₀+e₁ < |centeredKernelStatistic M (fun ω => F (J U₁ b ω)-F (J U₀ a ω)) p|} ≤
      μ₀.real {p | e₀ < |centeredKernelStatistic μ₀ X₀ p|} +
      μ₁.real {p | e₁ < |centeredKernelStatistic μ₁ X₁ p|} := by
  intro M U₀ U₁ F J q₀ Upre μ₀ X₀ q₁ μ₁ ρ hρ Q X₁ hGapA hGapB hGapPost
  let hs' (l : I) := (mul_pos hα (cutoffTime_pos hr₀ b)).le.trans (hs l)
  let ht' (l : I) := (mul_pos hα (cutoffTime_pos hr₀ b)).le.trans (ht l)
  let X p := F (J U₀ b p)-F (J U₀ a p)
  let Y := physicalMarkedStageJumpTest hm hα U q i c f k s t
  have hX : Integrable X M :=
    (integrable_physicalMarkedTestedState_of_gap M hm hδ hr₀ b U₀ c f k s t hs' ht' hGapB).sub
      (integrable_physicalMarkedTestedState_of_gap M hm hδ hr₀ a U₀ c f k s t hs' ht' hGapA)
  have hY (p : Ω × (Fin N → UnitTorusCandidate)) : Y p = F (J U₁ b p)-F (J U₀ b p) := by
    simpa only [Y,J,U₁,U₀,physicalScreeningOnSchedulePrefix_operator] using
      physicalMarkedStageJumpTest_eq_operator hm hr₀ hα U q i b hb c f k s t hs ht p
  have hYI : Integrable Y M := ((integrable_physicalMarkedTestedState_of_gap M hm hδ hr₀ b U₁ c f k s t hs' ht'
    hGapPost).sub (integrable_physicalMarkedTestedState_of_gap M hm hδ hr₀ b U₀ c f k s t hs' ht' hGapB)).congr
      (.of_forall fun p => (hY p).symm)
  have hEq : (fun p => F (J U₁ b p)-F (J U₀ a p)) = fun p => X p+Y p := by
    funext p
    rw [hY]
    dsimp only [X]
    abel
  have h₀ : M.real {p | e₀ < |centeredKernelStatistic M X p|} =
      μ₀.real {p | e₀ < |centeredKernelStatistic μ₀ X₀ p|} :=
    measureReal_physicalMarkedClockIncrement_on_prefix_eq (Nat.le_of_lt i.isLt)
      hm hr₀ L a b U q c f k s t hs' ht' e₀
  have h₁ : M.real {p | e₁ < |centeredKernelStatistic M Y p|} =
      μ₁.real {p | e₁ < |centeredKernelStatistic μ₁ X₁ p|} :=
    measureReal_physicalMarkedStageJumpTest_on_prefix_eq hm hα L U q i c f k s t e₁
  rw [hEq,← h₀,← h₁]
  exact measureReal_centeredKernelStatistic_add_abs_gt_le X Y hX hYI e₀ e₁

end FixedMass
