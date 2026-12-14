import FixedMass.PhysicalInitialComparablePointDecomposition
import FixedMass.NonlinearScheduleRemainder

/-! Initial nonlinear point remainder at an observation radius
comparable to the microscopic radius. -/

open Function MeasureTheory PAM4D Set
open scoped FixedMass

noncomputable section
namespace FixedMass

local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩

set_option maxHeartbeats 2600000 in
theorem UnitTorusMollifier.exists_measure_initialComparablePoint_remainder_le
    (φ : UnitTorusMollifier) {m δ α c A J strength S : ℝ} (hm : 0 < m) (hδ : 0 < δ)
    (hδsmall : δ ≤ 1/4) (hα : 0 < α) (hc : 0 < c) (hA : 0 < A) (hJ : 0 < J)
    (hstrength : 0 < strength) (hS : 0 ≤ S) :
    ∃ B > 0, ∀ {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
      (W : WhiteNoiseLaw (volume : Measure UnitTorus) P) {ε counterterm R z : ℝ}
      (hε : 0 < ε) (hε₁ : ε < 1),
      ε*(2*(φ.radius+3)) < 1 → A*c^2 ≤ 1/8 → |counterterm| * (c*ε)^2 ≤ 1/8 →
      c*ε ≤ 1 → 2*Real.pi*(c*ε) ≤ 1 → α*R^2 ≤ 1 → 2*(α*(c*ε)^2) ≤ 1 →
      |counterterm| * (c*ε)^2 ≤ S*coupling strength ε^2 →
      coupling strength ε ≤ 1 → ∀ (hR : 0 < R), c*ε ≤ R → R ≤ 2*(c*ε) →
      0 < z → 1 ≤ logCutoff ε*z^2 → ∀ x y : UnitTorus,
        let r := c*ε
        let hr := mul_pos hc hε
        let hθ := mul_pos hα (sq_pos_of_pos hR)
        let U := clampedScreeningInitial hA.le strength ε counterterm (φ.sample W ε) (φ.measurable_sample W ε)
        let K := cutoffGreen m (r^2) hm (pow_pos hr 2)
        let V (ω : Ω) := effectivePotential K (U.operator ω)
        let Y (ω : Ω) := R^6*(physicalHeatSmoothedKernel hθ (V ω) (x,y)).re
        let ψ := diagonalTensorTest (fun _ : Fin 1 ↦ R^6)
          (fun _ ↦ unitTorusRealHeatBump hθ x) (fun _ ↦ unitTorusRealHeatBump hθ y)
        let G := microscopicGaussianPairing φ W ε (coupling strength ε) ψ
        (∀ᵐ ω ∂P, physicalScreeningGapAt m hm hr δ (U.operator ω)) →
        P.real {ω | B*z^2 < |centeredKernelStatistic P Y ω-G ω|} ≤ 2*Real.exp (-(J*logCutoff ε*z^2)) := by
  obtain ⟨T,hT,hTrunc⟩ := φ.exists_measure_initialComparableTruncationPoint_le hA hα hc hJ hstrength
  obtain ⟨Q,hQ,hQuad⟩ := φ.exists_measure_initialComparableQuadraticPoint_le hm hδ hδsmall hα hc hJ hstrength hS
  refine ⟨T+Q,by positivity,?_⟩
  intro Ω _ P _ W ε counterterm R z hε hε₁ hClear hSize hTerm hr₁ hπ hTime ht0 hTerm' hg hR hrR hR' hz hzL
    x y r hr hθ U K V Y ψ G hGap
  have hCut : α*r^2 ≤ α*R^2 := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hr.le hrR 2) hα.le
  let t (ω : Ω) := R^6*∫ u : UnitTorus,
    compactTorusHeat4 1 (α*R^2) (x-u)*compactTorusHeat4 1 (α*R^2) (y-u)*
      physicalInitialTruncationError φ W A strength ε ω u
  let q (ω : Ω) := R^6*(physicalHeatSmoothedKernel hθ (V ω-U.operator ω) (x,y)).re
  have hDecomp := centered_physicalInitialPoint_eq_gaussian_add_corrections hm hr hR hδ hα hA.le hθ hCut
    φ W strength hε counterterm x y hGap
  have hE : (fun ω ↦ centeredKernelStatistic P Y ω-G ω) =
      fun ω ↦ centeredKernelStatistic P t ω+centeredKernelStatistic P q ω := by
    funext ω
    have h : centeredKernelStatistic P Y ω =
        G ω+centeredKernelStatistic P t ω+centeredKernelStatistic P q ω := hDecomp ω
    linarith only [h]
  have hT' := hTrunc W hε hε₁ hClear hR hTime hR' hz hzL x y
  have hQ' := hQuad W hA.le hε hε₁ hClear hSize hTerm hr₁ hπ ht0 hTerm' hg hR hR' hCut hz hzL x y
  rw [show (T+Q)*z^2 = T*z^2+Q*z^2 by ring]
  have hSet : {ω | T*z^2+Q*z^2 < |centeredKernelStatistic P Y ω-G ω|} =
      {ω | T*z^2+Q*z^2 < |centeredKernelStatistic P t ω+centeredKernelStatistic P q ω|} := by
    ext ω
    exact Iff.of_eq (congrArg (fun u : ℝ ↦ T*z^2+Q*z^2 < |u|) (congrFun hE ω))
  rw [hSet]
  exact (measureReal_abs_add_gt_le (centeredKernelStatistic P t) (centeredKernelStatistic P q) (T*z^2) (Q*z^2)).trans
    ((add_le_add hT' hQ').trans_eq (by ring))

end FixedMass
