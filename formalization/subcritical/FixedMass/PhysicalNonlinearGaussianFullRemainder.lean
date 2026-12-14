import FixedMass.PhysicalNonlinearInitialCentered
import FixedMass.NonlinearScheduleRemainder

/-! The two microscopic corrections can be added to the screened suffix
on the same original full sample, with a single centering measure. -/

open Filter Function MeasureTheory PAM4D Set
open scoped BigOperators ENNReal FixedMass

noncomputable section
namespace FixedMass

local instance : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

private theorem centeredKernelStatistic_comp_measurePreserving_integrable
    {Ω Ξ : Type*} [MeasurableSpace Ω] [MeasurableSpace Ξ] {μ : Measure Ω} {ν : Measure Ξ}
    {f : Ω → Ξ} (hf : MeasurePreserving f μ ν) (F : Ξ → ℝ) (hF : Integrable F ν) (p : Ω) :
    centeredKernelStatistic μ (F ∘ f) p = centeredKernelStatistic ν F (f p) := by
  have hM : AEStronglyMeasurable F (μ.map f) := by rw [hf.map_eq]; exact hF.aestronglyMeasurable
  have h := integral_map hf.measurable.aemeasurable hM
  rw [hf.map_eq] at h
  simp only [centeredKernelStatistic,comp_apply,← h]

set_option maxHeartbeats 1300000 in
theorem physicalInitialGaussianCandidateLaw_centered_identity
    {Ω I : Type*} [MeasurableSpace Ω] [Fintype I] {P : Measure Ω} [IsProbabilityMeasure P]
    {m r₀ δ α B : ℝ} (hm : 0 < m) (hr₀ : 0 < r₀) (hδ : 0 < δ) (hα : 0 < α) (hB : 0 ≤ B)
    (φ : UnitTorusMollifier) (W : WhiteNoiseLaw (volume : Measure UnitTorus) P)
    (strength : ℝ) {ε : ℝ} (hε : 0 < ε) (counterterm L : ℝ)
    {n : ℕ} (q : Fin n → ScreeningRadius)
    (c : I → ℝ) (f k : I → C(UnitTorus, ℝ)) (s t : I → ℝ)
    (hs : ∀ i, α*r₀^2 ≤ s i) (ht : ∀ i, α*r₀^2 ≤ t i) :
    let hθ := mul_pos hα (sq_pos_of_pos hr₀)
    let F := physicalMixedHeatTensorFunctional c f k s t (fun i ↦ hθ.le.trans (hs i)) (fun i ↦ hθ.le.trans (ht i))
    let U := clampedScreeningInitial hB strength ε counterterm (φ.sample W ε) (φ.measurable_sample W ε)
    let ψ := diagonalTensorTest c (fun i ↦ unitCoarseResidualHeatTest (s i) (f i))
      (fun i ↦ unitCoarseResidualHeatTest (t i) (k i))
    let G := microscopicGaussianPairing φ W ε (coupling strength ε) ψ
    let T (ω : Ω) := ∫ x, ψ x*physicalInitialTruncationError φ W B strength ε ω x
    let Q := physicalKernelSourceCellPairing (physicalQuadraticCorrectionKernel hm hr₀ hθ U)
      (physicalResidualTensorTest c f k s t (α*r₀^2)) univ
    let μ := physicalScreeningProductLaw P L q
    let U' := physicalScreeningOnSchedulePrefix m hm U q (Nat.zero_le n)
    let Z p := F (ordinaryEffectivePath hm r₀ U'.operator 0 p)
    (∀ᵐ ω ∂P, physicalScreeningGapAt m hm hr₀ δ (U.operator ω)) →
    ∀ p : Ω × (Fin n → UnitTorusCandidate), centeredKernelStatistic μ Z p =
      G p.1+centeredKernelStatistic μ (T ∘ Prod.fst) p+centeredKernelStatistic μ (Q ∘ Prod.fst) p := by
  intro hθ F U ψ G T Q μ U' Z hGap
  let V (p : Ω) := F (effectivePotential (cutoffGreen m (r₀^2) hm (pow_pos hr₀ 2)) (U.operator p))
  have hI : Integrable V P :=
    integrable_physicalMixedHeatTensorFunctional_effectivePotential_of_gap hm hr₀ hδ U hGap c f k s t _ _
  have hM := measurePreserving_physicalScreeningProductLaw_fst P L q
  obtain ⟨hIT,hIQ,hInit⟩ :=
    centered_physicalInitialTest_eq_gaussian_add_corrections hm hr₀ hδ hα hB φ W strength hε counterterm
      c f k s t hs ht hGap
  have hZ : Z = V ∘ Prod.fst := by
    funext p
    have hU : U'.operator p = U.operator p.1 := by
      exact (physicalScreeningOnSchedulePrefix_operator m hm U q (Nat.zero_le n) p).trans
        (physicalScreeningPrefixOperator_zero m hm U q p)
    change F (ordinaryEffectivePath hm r₀ U'.operator 0 p) = V p.1
    rw [ordinaryEffectivePath_eq_at_logRadius hm hr₀ U'.operator 0]
    simp only [Real.exp_zero,mul_one,hU,V]
  intro p
  rw [hZ,centeredKernelStatistic_comp_measurePreserving_integrable hM V hI,
    centeredKernelStatistic_comp_measurePreserving_integrable hM T hIT,
    centeredKernelStatistic_comp_measurePreserving_integrable hM Q hIQ]
  exact hInit p.1

theorem measureReal_centered_gaussian_start_remainder_abs_gt_le
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    (F I G T Q : Ω → ℝ)
    (hInit : ∀ p, centeredKernelStatistic μ I p = G p+T p+Q p)
    (u v w a b c : ℝ)
    (hPath : μ.real {p | u < |centeredKernelStatistic μ F p-centeredKernelStatistic μ I p|} ≤ a)
    (hTruncation : μ.real {p | v < |T p|} ≤ b)
    (hQuadratic : μ.real {p | w < |Q p|} ≤ c) :
    μ.real {p | u+v+w < |centeredKernelStatistic μ F p-G p|} ≤ a+b+c := by
  let X (p : Ω) := centeredKernelStatistic μ F p-centeredKernelStatistic μ I p
  have hEq : (fun p ↦ centeredKernelStatistic μ F p-G p) = fun p ↦ (X p+T p)+Q p := by
    funext p
    dsimp only [X]
    rw [hInit]
    ring
  have hEvent : {p | u+v+w < |centeredKernelStatistic μ F p-G p|} =
      {p | u+v+w < |(X p+T p)+Q p|} := by
    ext p
    change (u+v+w < |centeredKernelStatistic μ F p-G p|) ↔ (u+v+w < |(X p+T p)+Q p|)
    rw [show centeredKernelStatistic μ F p-G p = (X p+T p)+Q p from congrFun hEq p]
  rw [hEvent]
  exact (measureReal_abs_add_gt_le (fun p ↦ X p+T p) Q (u+v) w).trans
    (add_le_add ((measureReal_abs_add_gt_le X T u v).trans (add_le_add hPath hTruncation)) hQuadratic)

end FixedMass
