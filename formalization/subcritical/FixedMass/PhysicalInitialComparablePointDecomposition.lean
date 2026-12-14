import FixedMass.PhysicalNonlinearInitialCentered
import FixedMass.PhysicalNonlinearPointTest
import FixedMass.PhysicalInitialComparableQuadratic
import FixedMass.PhysicalInitialComparableTruncation

/-! At the microscopic start, pointwise comparison removes exactly
the raw Gaussian field on the same realization. -/

open Function MeasureTheory PAM4D Set
open scoped BigOperators FixedMass InnerProductSpace

noncomputable section
namespace FixedMass

local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩

set_option maxHeartbeats 2600000 in
theorem physicalInitialPoint_decomposition
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {m r₀ R δ α B θ : ℝ} (hm : 0 < m) (hr₀ : 0 < r₀) (hR : 0 < R)
    (hδ : 0 < δ) (hα : 0 < α) (hB : 0 ≤ B) (hθ : 0 < θ) (hCut : α*r₀^2 ≤ θ)
    (φ : UnitTorusMollifier) (W : WhiteNoiseLaw (volume : Measure UnitTorus) P)
    (strength : ℝ) {ε : ℝ} (hε : 0 < ε) (counterterm : ℝ) (x y : UnitTorus) :
    let U := clampedScreeningInitial hB strength ε counterterm (φ.sample W ε) (φ.measurable_sample W ε)
    let K := cutoffGreen m (r₀^2) hm (pow_pos hr₀ 2)
    let V (ω : Ω) := effectivePotential K (U.operator ω)
    let Y (ω : Ω) := R^6*(physicalHeatSmoothedKernel hθ (V ω) (x,y)).re
    let ψ := diagonalTensorTest (fun _ : Fin 1 ↦ R^6)
      (fun _ ↦ unitTorusRealHeatBump hθ x) (fun _ ↦ unitTorusRealHeatBump hθ y)
    let G := microscopicGaussianPairing φ W ε (coupling strength ε) ψ
    let T (ω : Ω) := R^6*∫ u : UnitTorus, compactTorusHeat4 1 θ (x-u)*compactTorusHeat4 1 θ (y-u)*
      physicalInitialTruncationError φ W B strength ε ω u
    let Q (ω : Ω) := R^6*(physicalHeatSmoothedKernel hθ (V ω-U.operator ω) (x,y)).re
    (∀ᵐ ω ∂P, physicalScreeningGapAt m hm hr₀ δ (U.operator ω)) →
    Integrable T P ∧ Integrable Q P ∧
      (∀ ω, Y ω = G ω+T ω+Q ω-counterterm*(∫ u, ψ u)) ∧
      ∀ ω, centeredKernelStatistic P Y ω =
        G ω+centeredKernelStatistic P T ω+centeredKernelStatistic P Q ω := by
  intro U K V Y ψ G T Q hGap
  let t := θ/2
  let ht : 0 < t := half_pos hθ
  let α' := α/2
  have hα' : 0 < α' := half_pos hα
  have hc : α'*r₀^2 ≤ t := (show α'*r₀^2 = (α*r₀^2)/2 by dsimp only [α']; ring).trans_le
    (div_le_div_of_nonneg_right hCut (by norm_num))
  let c (_ : Fin 1) := R^6
  let f (_ : Fin 1) := unitTorusRealHeatBump ht x
  let k (_ : Fin 1) := unitTorusRealHeatBump ht y
  let s (_ : Fin 1) := t
  let F := physicalMixedHeatTensorFunctional c f k s s (fun _ ↦ ht.le) (fun _ ↦ ht.le)
  let Ψ := diagonalTensorTest c (fun i ↦ unitCoarseResidualHeatTest (s i) (f i))
    (fun i ↦ unitCoarseResidualHeatTest (s i) (k i))
  have hDecomp := centered_physicalInitialTest_eq_gaussian_add_corrections
    (I := Fin 1) hm hr₀ hδ hα' hB φ W strength hε counterterm c f k s s (fun _ ↦ hc) (fun _ ↦ hc) hGap
  obtain ⟨hIT,hIQ,hAll⟩ := hDecomp
  have hF (A : UnitTorusOperator) : F A = R^6*(physicalHeatSmoothedKernel hθ A (x,y)).re := by
    dsimp only [F]
    rw [physicalMixedHeatTensorFunctional_apply,Fin.sum_univ_one]
    change R^6*(⟪torusFourierHeat t ht.le (unitCoarseTestL2 (unitTorusRealHeatBump ht x)),
      A (torusFourierHeat t ht.le (unitCoarseTestL2 (unitTorusRealHeatBump ht y)))⟫_ℂ).re = _
    rw [unitCoarseTestL2_unitTorusRealHeatBump,unitCoarseTestL2_unitTorusRealHeatBump,
      physicalHeatVector_add ht ht x,physicalHeatVector_add ht ht y]
    exact congrArg (fun z : ℂ ↦ R^6*z.re)
      (physicalHeatSmoothedKernel_congr_time (add_pos ht ht) hθ (by dsimp only [t]; ring) A x y)
  have hTime : t+t = θ := by dsimp only [t]; ring
  have hψ : Ψ = ψ := by
    dsimp only [Ψ,ψ,s,f,k,c]
    simp only [unitCoarseResidualHeatTest_unitTorusRealHeatBump ht.le ht]
    rw [unitTorusRealHeatBump_congr_time (add_pos_of_nonneg_of_pos ht.le ht) hθ hTime,
      unitTorusRealHeatBump_congr_time (add_pos_of_nonneg_of_pos ht.le ht) hθ hTime]
  let hαt := mul_pos hα' (sq_pos_of_pos hr₀)
  let Q₀ := physicalKernelSourceCellPairing (physicalQuadraticCorrectionKernel hm hr₀ hαt U)
    (physicalResidualTensorTest c f k s s (α'*r₀^2)) univ
  have hQ : Q₀ = Q := by
    funext p
    exact (physicalInitialQuadraticPairing_residualTensor_eq_tested_operator hm hr₀ hα' U p
      c f k s s (fun _ ↦ hc) (fun _ ↦ hc)).trans (hF (V p-U.operator p))
  have hT : (fun p ↦ ∫ u, Ψ u*physicalInitialTruncationError φ W B strength ε p u) = T := by
    funext p
    rw [hψ]
    change (∫ u, ψ u*physicalInitialTruncationError φ W B strength ε p u) =
      R^6*∫ u, compactTorusHeat4 1 θ (x-u)*compactTorusHeat4 1 θ (y-u)*
        physicalInitialTruncationError φ W B strength ε p u
    rw [← integral_const_mul]
    apply integral_congr_ae
    exact ae_of_all _ fun u ↦ by
      simp only [ψ,diagonalTensorTest_apply,physicalCoarseTensorTest,ContinuousMap.coe_mk,Fin.sum_univ_one]
      change (R^6*compactTorusHeat4 1 θ (x-u)*compactTorusHeat4 1 θ (y-u))*
        physicalInitialTruncationError φ W B strength ε p u = _
      ring
  have hY : (fun p ↦ F (V p)) = Y := funext (fun p ↦ hF (V p))
  change Integrable (fun p ↦ ∫ u, Ψ u*physicalInitialTruncationError φ W B strength ε p u) P at hIT
  change Integrable Q₀ P at hIQ
  rw [hT] at hIT
  rw [hQ] at hIQ
  refine ⟨hIT,hIQ,?_,?_⟩
  · intro ω
    have h := physicalInitialTest_eq_gaussian_add_corrections hm hr₀ hα' hB φ W strength ε counterterm
      c f k s s (fun _ ↦ hc) (fun _ ↦ hc) ω
    change F (V ω) = microscopicGaussianPairing φ W ε (coupling strength ε) Ψ ω+
      (∫ u, Ψ u*physicalInitialTruncationError φ W B strength ε ω u)+Q₀ ω-counterterm*(∫ u, Ψ u) at h
    have hTω := congrFun hT ω
    change (∫ u, Ψ u*physicalInitialTruncationError φ W B strength ε ω u) = T ω at hTω
    rw [hF,hTω,hψ,hQ] at h
    exact h
  intro ω
  have h := hAll ω
  change centeredKernelStatistic P (fun p ↦ F (V p)) ω =
    microscopicGaussianPairing φ W ε (coupling strength ε) Ψ ω+
      centeredKernelStatistic P (fun p ↦ ∫ u, Ψ u*physicalInitialTruncationError φ W B strength ε p u) ω+
      centeredKernelStatistic P Q₀ ω at h
  rw [hY,hT,hψ,hQ] at h
  exact h

theorem centered_physicalInitialPoint_eq_gaussian_add_corrections
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {m r₀ R δ α B θ : ℝ} (hm : 0 < m) (hr₀ : 0 < r₀) (hR : 0 < R)
    (hδ : 0 < δ) (hα : 0 < α) (hB : 0 ≤ B) (hθ : 0 < θ) (hCut : α*r₀^2 ≤ θ)
    (φ : UnitTorusMollifier) (W : WhiteNoiseLaw (volume : Measure UnitTorus) P)
    (strength : ℝ) {ε : ℝ} (hε : 0 < ε) (counterterm : ℝ) (x y : UnitTorus) :
    let U := clampedScreeningInitial hB strength ε counterterm (φ.sample W ε) (φ.measurable_sample W ε)
    let K := cutoffGreen m (r₀^2) hm (pow_pos hr₀ 2)
    let V (ω : Ω) := effectivePotential K (U.operator ω)
    let Y (ω : Ω) := R^6*(physicalHeatSmoothedKernel hθ (V ω) (x,y)).re
    let ψ := diagonalTensorTest (fun _ : Fin 1 ↦ R^6)
      (fun _ ↦ unitTorusRealHeatBump hθ x) (fun _ ↦ unitTorusRealHeatBump hθ y)
    let G := microscopicGaussianPairing φ W ε (coupling strength ε) ψ
    let T (ω : Ω) := R^6*∫ u : UnitTorus, compactTorusHeat4 1 θ (x-u)*compactTorusHeat4 1 θ (y-u)*
      physicalInitialTruncationError φ W B strength ε ω u
    let Q (ω : Ω) := R^6*(physicalHeatSmoothedKernel hθ (V ω-U.operator ω) (x,y)).re
    (∀ᵐ ω ∂P, physicalScreeningGapAt m hm hr₀ δ (U.operator ω)) →
    ∀ ω, centeredKernelStatistic P Y ω =
      G ω+centeredKernelStatistic P T ω+centeredKernelStatistic P Q ω := by
  intro U K V Y ψ G T Q hGap
  exact (physicalInitialPoint_decomposition hm hr₀ hR hδ hα hB hθ hCut
    φ W strength hε counterterm x y hGap).2.2.2

end FixedMass
