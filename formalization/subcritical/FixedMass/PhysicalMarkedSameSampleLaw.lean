import FixedMass.PhysicalMarkedSameSample
import FixedMass.PhysicalNonlinearCenteredPath

/-! The tested marked increment tails on each physical prefix are the
same tails on the original full marked sample. -/

open Function MeasureTheory PAM4D Set
open scoped FixedMass

noncomputable section
namespace FixedMass

local instance physicalMarkedSameSampleLawUnitFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩

set_option maxHeartbeats 2600000 in
set_option maxRecDepth 3500 in
theorem measureReal_physicalMarkedClockIncrement_on_prefix_eq
    {Ω I : Type*} [MeasurableSpace Ω] [Fintype I] {P : Measure Ω} [IsProbabilityMeasure P]
    {n N : ℕ} (h : n ≤ N) {m r₀ : ℝ} (hm : 0 < m) (hr₀ : 0 < r₀)
    (L a b : ℝ) (U : ScreeningPotentialSection Ω) (q : Fin N → ScreeningRadius)
    (c : I → ℝ) (f k : I → C(UnitTorus, ℝ)) (s t : I → ℝ) (hs : ∀ i, 0 ≤ s i) (ht : ∀ i, 0 ≤ t i)
    (u : ℝ) :
    let M := physicalScreeningProductLaw P L q
    let μ := physicalScreeningProductLaw P L (q ∘ Fin.castLE h)
    let U₀ := physicalScreeningOnProduct m hm U (q ∘ Fin.castLE h)
    let U₁ := physicalScreeningOnSchedulePrefix m hm U q h
    let F := physicalMixedHeatTensorFunctional c f k s t hs ht
    let J₀ v p := effectiveMarked (cutoffGreenLog m hm r₀ v) (U₀.operator p)
    let J₁ v p := effectiveMarked (cutoffGreenLog m hm r₀ v) (U₁.operator p)
    M.real {p | u < |centeredKernelStatistic M (fun ω => F (J₁ b ω)-F (J₁ a ω)) p|} =
      μ.real {p | u < |centeredKernelStatistic μ (fun ω => F (J₀ b ω)-F (J₀ a ω)) p|} := by
  intro M μ U₀ U₁ F J₀ J₁
  let g := screeningPrefixView (Ω := Ω) h
  have hg := measurePreserving_screeningPrefixView P L h q
  have hGreen (v : ℝ) (p : Ω × (Fin n → UnitTorusCandidate)) :
      J₀ v p = effectiveMarked (cutoffGreen m (cutoffTime r₀ v) hm (cutoffTime_pos hr₀ v)) (U₀.operator p) := by
    simp only [J₀,cutoffGreenLog,cutoffGreenPath_of_pos hm (cutoffTime_pos hr₀ v)]
  have hJ (v : ℝ) (x : UnitTorusL2) : Measurable (fun p => J₀ v p x) := by
    simp only [hGreen]
    exact (U₀.measurable_effectiveAction m (cutoffTime r₀ v) hm (cutoffTime_pos hr₀ v) x).snd.fst
  have hFun (v : ℝ) : Measurable (fun p => F (J₀ v p)) :=
    measurable_physicalMixedHeatTensor_of_measurable_apply (J₀ v) (hJ v) c f k s t hs ht
  let G (p : Ω × (Fin n → UnitTorusCandidate)) := F (J₀ b p)-F (J₀ a p)
  have hEq : (fun p => F (J₁ b p)-F (J₁ a p)) = G ∘ g := by
    funext p
    have hOp : U₁.operator p = U₀.operator (g p) :=
      physicalScreeningOnSchedulePrefix_operator m hm U q h p
    simp only [J₀,J₁,G,Function.comp_apply,hOp]
  rw [hEq]
  exact measureReal_centeredKernelStatistic_abs_gt_comp_measurePreserving hg G ((hFun b).sub (hFun a)) u

set_option maxHeartbeats 1300000 in
theorem measureReal_physicalMarkedStageJumpTest_on_prefix_eq
    {Ω I : Type*} [MeasurableSpace Ω] [Fintype I] {P : Measure Ω} [IsProbabilityMeasure P]
    {n : ℕ} {m α : ℝ} (hm : 0 < m) (hα : 0 < α) (L : ℝ)
    (U : ScreeningPotentialSection Ω) (q : Fin n → ScreeningRadius) (i : Fin n)
    (c : I → ℝ) (f k : I → C(UnitTorus, ℝ)) (s t : I → ℝ) (u : ℝ) :
    let q₀ := physicalStagePrefix q i
    let M := physicalScreeningProductLaw P L q
    let μ := physicalScreeningProductLaw P L q₀
    let ρ := (q i).radius
    let hρ := (q i).radius_pos
    let hθ := mul_pos hα (sq_pos_of_pos hρ)
    let U₀ := physicalScreeningPrefixSection m hm U q₀
    let U₁ := physicalScreeningOnProduct m hm U q₀
    let Q := physicalMarkedLastJumpKernel hm hρ hθ U₀ U₁
    let F := physicalKernelSourceCellPairing (fun z => (Q z).re)
      (physicalResidualTensorTest c f k s t (α*ρ^2)) univ
    M.real {p | u < |centeredKernelStatistic M (physicalMarkedStageJumpTest hm hα U q i c f k s t) p|} =
      μ.real {p | u < |centeredKernelStatistic μ F p|} := by
  intro q₀ M μ ρ hρ hθ U₀ U₁ Q F
  have hF : Measurable F := measurable_physicalKernelSourceCellPairing _
    (Complex.continuous_re.measurable.comp (measurable_physicalMarkedLastJumpKernel hm hρ hθ U₀ U₁)) _ _
  exact measureReal_centeredKernelStatistic_abs_gt_comp_measurePreserving
    (measurePreserving_screeningPrefixView P L i.isLt q) F hF u

theorem measureReal_centeredKernelStatistic_add_abs_gt_le
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]
    (X Y : Ω → ℝ) (hX : Integrable X μ) (hY : Integrable Y μ) (a b : ℝ) :
    μ.real {ω | a+b < |centeredKernelStatistic μ (fun p => X p+Y p) ω|} ≤
      μ.real {ω | a < |centeredKernelStatistic μ X ω|}+
      μ.real {ω | b < |centeredKernelStatistic μ Y ω|} := by
  refine (measureReal_mono ?_).trans (measureReal_union_le _ _)
  intro ω hω
  by_contra hn
  obtain ⟨h₁,h₂⟩ := not_or.mp hn
  have h₁' : |centeredKernelStatistic μ X ω| ≤ a := le_of_not_gt h₁
  have h₂' : |centeredKernelStatistic μ Y ω| ≤ b := le_of_not_gt h₂
  have hXY : centeredKernelStatistic μ (fun p => X p+Y p) ω =
      centeredKernelStatistic μ X ω+centeredKernelStatistic μ Y ω :=
    centeredKernelStatistic_add hX hY ω
  have hb := (abs_add_le ..).trans (add_le_add h₁' h₂')
  change a+b < |centeredKernelStatistic μ (fun p => X p+Y p) ω| at hω
  rw [hXY] at hω
  exact (not_lt_of_ge hb) hω

end FixedMass
