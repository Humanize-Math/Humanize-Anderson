import FixedMass.PhysicalNonlinearSameSample

/-! The exact interval and jump tails can be evaluated on the whole
scheme's physical law, with the centering computed on that same law. -/

open Filter Function MeasureTheory PAM4D Set
open scoped BigOperators ENNReal FixedMass

noncomputable section
namespace FixedMass

local instance : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

def physicalFrozenNonlinearIntervalTensorTest {Ω I : Type*} [MeasurableSpace Ω] [Fintype I]
    {m r₀ α : ℝ} (hm : 0 < m) (hr₀ : 0 < r₀) (hα : 0 < α) (U : ScreeningPotentialSection Ω)
    (a b : ℝ) (c : I → ℝ) (f k : I → C(UnitTorus, ℝ)) (s t : I → ℝ) (p : Ω) : ℝ :=
  ∫ v in a..b, physicalFrozenNonlinearPairing hm hr₀ hα U.operator
    (fun z ↦ physicalResidualTensorTest c f k s t (α*cutoffTime r₀ z.1) z.2) univ v p

set_option maxHeartbeats 2000000 in
theorem measurable_physicalFrozenNonlinearIntervalTensorTest {Ω I : Type*} [MeasurableSpace Ω] [Fintype I]
    {m r₀ α : ℝ} (hm : 0 < m) (hr₀ : 0 < r₀) (hα : 0 < α) (U : ScreeningPotentialSection Ω)
    (a b : ℝ) (c : I → ℝ) (f k : I → C(UnitTorus, ℝ)) (s t : I → ℝ) :
    Measurable (physicalFrozenNonlinearIntervalTensorTest hm hr₀ hα U a b c f k s t) := by
  let ψ (p : ℝ × (UnitTorus × UnitTorus)) := physicalResidualTensorTest c f k s t (α*cutoffTime r₀ p.1) p.2
  let θ (v : ℝ) := α*cutoffTime r₀ v
  have hc : Continuous (cutoffTime r₀) :=
    continuous_iff_continuousAt.2 (fun v ↦ (hasDerivAt_cutoffTime r₀ v).continuousAt)
  have hθ : Measurable θ := hc.measurable.const_mul α
  have hψ : Measurable ψ := measurable_physicalResidualTensorTest_apply c f k s t θ hθ
  let G : Ω × ℝ → ℝ := uncurry (physicalFrozenNonlinearPairing hm hr₀ hα U.operator ψ univ) ∘ Prod.swap
  have hTime : Measurable (uncurry (physicalFrozenNonlinearPairing hm hr₀ hα U.operator ψ univ)) :=
    measurable_physicalFrozenNonlinearPairing hm hr₀ hα U.bound_nonneg U.operator
      U.operator_norm_le U.operator_measurable ψ hψ univ
  have hG : Measurable G := hTime.comp (show Measurable (Prod.swap : Ω × ℝ → ℝ × Ω) from measurable_swap)
  have hν (v w : ℝ) : Measurable (fun p ↦ ∫ s in Ioc v w, G (p,s)) :=
    (hG.stronglyMeasurable.integral_prod_right' (ν := (volume : Measure ℝ).restrict (Ioc v w))).measurable
  change Measurable (fun p ↦ (∫ s in Ioc a b, G (p,s)) - (∫ s in Ioc b a, G (p,s)))
  exact (hν a b).sub (hν b a)

set_option maxHeartbeats 850000 in
theorem physicalFrozenNonlinearIntervalTensorTest_reindex {Ω Ξ I : Type*}
    [MeasurableSpace Ω] [MeasurableSpace Ξ] [Fintype I]
    {m r₀ α : ℝ} (hm : 0 < m) (hr₀ : 0 < r₀) (hα : 0 < α) (U : ScreeningPotentialSection Ξ)
    (g : Ω → Ξ) (hg : Measurable g) (a b : ℝ)
    (c : I → ℝ) (f k : I → C(UnitTorus, ℝ)) (s t : I → ℝ) :
    physicalFrozenNonlinearIntervalTensorTest hm hr₀ hα (U.reindex g hg) a b c f k s t =
      physicalFrozenNonlinearIntervalTensorTest hm hr₀ hα U a b c f k s t ∘ g := by
  funext p
  simp only [physicalFrozenNonlinearIntervalTensorTest,comp_apply,physicalFrozenNonlinearPairing,
    ordinaryEffectivePath,ScreeningPotentialSection.operator_reindex]

theorem measureReal_physicalFrozenNonlinearIntervalTensorTest_eq_prefix
    {Ω I : Type*} [MeasurableSpace Ω] [Fintype I] {P : Measure Ω} [IsProbabilityMeasure P]
    {n ℓ : ℕ} (h : ℓ ≤ n) {m r₀ α : ℝ} (hm : 0 < m) (hr₀ : 0 < r₀) (hα : 0 < α)
    (U : ScreeningPotentialSection Ω) (q : Fin n → ScreeningRadius) (L a b y : ℝ)
    (c : I → ℝ) (f k : I → C(UnitTorus, ℝ)) (s t : I → ℝ) :
    let V := physicalScreeningOnSchedulePrefix m hm U q h
    let V' := physicalScreeningOnProduct m hm U (q ∘ Fin.castLE h)
    let μ := physicalScreeningProductLaw P L q
    let ν := physicalScreeningProductLaw P L (q ∘ Fin.castLE h)
    μ.real {p | y < |centeredKernelStatistic μ (physicalFrozenNonlinearIntervalTensorTest hm hr₀ hα V a b c f k s t) p|} =
      ν.real {p | y < |centeredKernelStatistic ν (physicalFrozenNonlinearIntervalTensorTest hm hr₀ hα V' a b c f k s t) p|} := by
  intro V V' μ ν
  let A := physicalFrozenNonlinearIntervalTensorTest hm hr₀ hα V' a b c f k s t
  have hA := measurable_physicalFrozenNonlinearIntervalTensorTest hm hr₀ hα V' a b c f k s t
  change μ.real {p | y < |centeredKernelStatistic μ (physicalFrozenNonlinearIntervalTensorTest hm hr₀ hα
    (V'.reindex (screeningPrefixView h) (measurable_screeningPrefixView h)) a b c f k s t) p|} = _
  rw [physicalFrozenNonlinearIntervalTensorTest_reindex]
  exact measureReal_centeredKernelStatistic_abs_gt_comp_measurePreserving
    (measurePreserving_screeningPrefixView P L h q) A hA y

set_option maxHeartbeats 850000 in
theorem measureReal_physicalOrdinaryStageJumpTest_eq_prefix
    {Ω I : Type*} [MeasurableSpace Ω] [Fintype I] {P : Measure Ω} [IsProbabilityMeasure P] {n : ℕ}
    {m α : ℝ} (hm : 0 < m) (hα : 0 < α) (U : ScreeningPotentialSection Ω)
    (q : Fin n → ScreeningRadius) (i : Fin n) (L y : ℝ)
    (c : I → ℝ) (f k : I → C(UnitTorus, ℝ)) (s t : I → ℝ) :
    let q' := physicalStagePrefix q i
    let ρ := (q' (Fin.last i.val)).radius
    let hρ := (q' (Fin.last i.val)).radius_pos
    let U₀ := physicalScreeningPrefixSection m hm U q'
    let U₁ := physicalScreeningOnProduct m hm U q'
    let Q := physicalOrdinaryLastJumpKernel hm hρ (mul_pos hα (sq_pos_of_pos hρ)) U₀ U₁
    let A := physicalKernelSourceCellPairing (fun z ↦ (Q z).re)
      (physicalResidualTensorTest c f k s t (α*ρ^2)) univ
    let μ := physicalScreeningProductLaw P L q
    let ν := physicalScreeningProductLaw P L q'
    μ.real {p | y < |centeredKernelStatistic μ (physicalOrdinaryStageJumpTest hm hα U q i c f k s t) p|} =
      ν.real {p | y < |centeredKernelStatistic ν A p|} := by
  intro q' ρ hρ U₀ U₁ Q A μ ν
  have hA : Measurable A := measurable_physicalKernelSourceCellPairing (fun z ↦ (Q z).re)
    (Complex.continuous_re.measurable.comp (measurable_physicalOrdinaryLastJumpKernel hm hρ _ U₀ U₁)) _ univ
  have hF : physicalOrdinaryStageJumpTest hm hα U q i c f k s t = A ∘ screeningPrefixView i.isLt := by
    have hQ : q' (Fin.last i.val) = q i := congrArg q (Fin.ext rfl)
    funext p
    simp only [physicalOrdinaryStageJumpTest,comp_apply,A,Q,ρ,hQ]
    rfl
  rw [hF]
  exact measureReal_centeredKernelStatistic_abs_gt_comp_measurePreserving
    (measurePreserving_screeningPrefixView P L i.isLt q) A hA y

end FixedMass
