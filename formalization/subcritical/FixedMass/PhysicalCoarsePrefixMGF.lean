import FixedMass.PhysicalNonlinearCoarseBridge
import FixedMass.PhysicalNonlinearPrefixTails
import FixedMass.PhysicalCoarseGaussianBranch

/-! The screened coarse and raw Gaussian MGF estimates both pull back
to the whole marked path without changing their centering. -/

open Filter Function MeasureTheory PAM4D ProbabilityTheory Set
open scoped BigOperators ENNReal FixedMass

noncomputable section
namespace FixedMass

local instance : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

theorem mgf_centeredKernelStatistic_comp_measurePreserving
    {Ω Ξ : Type*} [MeasurableSpace Ω] [MeasurableSpace Ξ] {μ : Measure Ω} {ν : Measure Ξ}
    {f : Ω → Ξ} (hf : MeasurePreserving f μ ν) (F : Ξ → ℝ) (hF : Measurable F) (t : ℝ) :
    mgf (centeredKernelStatistic μ (F ∘ f)) μ t = mgf (centeredKernelStatistic ν F) ν t := by
  have hC : Measurable (centeredKernelStatistic ν F) := hF.sub_const _
  let Y (p : Ξ) := Real.exp (t*centeredKernelStatistic ν F p)
  have hY : Measurable Y := Real.continuous_exp.measurable.comp (hC.const_mul _)
  have hEq : (fun p ↦ Real.exp (t*centeredKernelStatistic μ (F ∘ f) p)) = fun p ↦ Y (f p) := by
    funext p
    rw [centeredKernelStatistic_comp_measurePreserving hf F hF]
  rw [mgf,hEq,← integral_map hf.measurable.aemeasurable hY.aestronglyMeasurable,hf.map_eq]
  rfl

theorem centeredKernelStatistic_weighted_finset_sum {Ω I : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} (s : Finset I) (a : I → ℝ) (X : I → Ω → ℝ)
    (hX : ∀ i ∈ s, Integrable (X i) μ) (p : Ω) :
    centeredKernelStatistic μ (fun p ↦ ∑ i ∈ s, a i*X i p) p =
      ∑ i ∈ s, a i*centeredKernelStatistic μ (X i) p := by
  simp only [centeredKernelStatistic]
  rw [integral_finset_sum _ (fun i hi ↦ (hX i hi).const_mul _),← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun i _ ↦ by rw [integral_const_mul,mul_sub]

theorem mgf_physicalScreeningPrefix_processedPairing_eq_marginal
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {n ℓ : ℕ}
    (h : ℓ ≤ n) {m ρ t : ℝ} (hm : 0 < m) (hρ : 0 < ρ) (ht : 0 < t)
    (U : ScreeningPotentialSection Ω) (q : Fin n → ScreeningRadius) (L θ : ℝ)
    (ψ : C(UnitTorus × UnitTorus, ℝ)) :
    let V := physicalScreeningOnSchedulePrefix m hm U q h
    let V' := physicalScreeningOnProduct m hm U (q ∘ Fin.castLE h)
    let μ := physicalScreeningProductLaw P L q
    let ν := physicalScreeningProductLaw P L (q ∘ Fin.castLE h)
    let K := cutoffGreen m (ρ^2) hm (pow_pos hρ 2)
    let A (p : Ω × (Fin n → UnitTorusCandidate)) := effectivePotential K (V.operator p)
    let B (p : Ω × (Fin ℓ → UnitTorusCandidate)) := effectivePotential K (V'.operator p)
    mgf (centeredKernelStatistic μ (physicalFullKernelCellPairing ht A ψ univ)) μ θ =
      mgf (centeredKernelStatistic ν (physicalFullKernelCellPairing ht B ψ univ)) ν θ := by
  intro V V' μ ν K A B
  have hA (p : Ω × (Fin n → UnitTorusCandidate)) : A p = B (screeningPrefixView h p) := by
    exact congrArg (effectivePotential K) (physicalScreeningOnSchedulePrefix_operator m hm U q h p)
  have hEq : physicalFullKernelCellPairing ht A ψ univ =
      physicalFullKernelCellPairing ht B ψ univ ∘ screeningPrefixView h := by
    funext p
    simp only [physicalFullKernelCellPairing,hA,comp_apply]
  have hB (f : UnitTorusL2) : Measurable (fun p ↦ B p f) :=
    (V'.measurable_effectiveAction m (ρ^2) hm (pow_pos hρ 2) f).fst
  have hKernel := measurable_physicalHeatKernelField ht B hB
  have hMeas : Measurable (physicalFullKernelCellPairing ht B ψ univ) :=
    measurable_physicalKernelSourceCellPairing (fun z ↦ (physicalHeatSmoothedKernel ht (B z.2) z.1).re)
      (Complex.continuous_re.measurable.comp hKernel) ψ univ
  rw [hEq]
  exact mgf_centeredKernelStatistic_comp_measurePreserving
    (measurePreserving_screeningPrefixView P L h q) _ hMeas θ

end FixedMass
