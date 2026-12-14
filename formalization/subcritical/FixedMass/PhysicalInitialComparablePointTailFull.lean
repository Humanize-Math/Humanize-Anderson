import FixedMass.PhysicalInitialComparablePointTail
import FixedMass.PhysicalNonlinearPrefix
import FixedMass.PhysicalNonlinearIntegrability

/-! The microscopic point remainder on the full marked sample uses
the original white noise and the empty physical prefix. -/

open Function MeasureTheory PAM4D Set
open scoped FixedMass

noncomputable section
namespace FixedMass

local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩

set_option maxHeartbeats 2400000 in
theorem UnitTorusMollifier.exists_measure_initialComparablePoint_remainder_full_le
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
      0 < z → 1 ≤ logCutoff ε*z^2 → ∀ {n : ℕ} (q : Fin n → ScreeningRadius) (x y : UnitTorus),
        let r := c*ε
        let hr := mul_pos hc hε
        let hθ := mul_pos hα (sq_pos_of_pos hR)
        let U := clampedScreeningInitial hA.le strength ε counterterm (φ.sample W ε) (φ.measurable_sample W ε)
        let U' := physicalScreeningOnSchedulePrefix m hm U q (Nat.zero_le n)
        let V := ordinaryEffectivePath hm r U'.operator 0
        let μ := physicalScreeningProductLaw P (logCutoff ε) q
        let Y (ω : Ω × (Fin n → UnitTorusCandidate)) :=
          R^6*(physicalHeatSmoothedKernel hθ (V ω) (x,y)).re
        let ψ := diagonalTensorTest (fun _ : Fin 1 ↦ R^6)
          (fun _ ↦ unitTorusRealHeatBump hθ x) (fun _ ↦ unitTorusRealHeatBump hθ y)
        let G (ω : Ω × (Fin n → UnitTorusCandidate)) :=
          microscopicGaussianPairing φ W ε (coupling strength ε) ψ ω.1
        (∀ᵐ ω ∂P, physicalScreeningGapAt m hm hr δ (U.operator ω)) →
        μ.real {ω | B*z^2 < |centeredKernelStatistic μ Y ω-G ω|} ≤ 2*Real.exp (-(J*logCutoff ε*z^2)) := by
  obtain ⟨B,hB,h⟩ := φ.exists_measure_initialComparablePoint_remainder_le hm hδ hδsmall hα hc hA hJ hstrength hS
  refine ⟨B,hB,?_⟩
  intro Ω _ P _ W ε counterterm R z hε hε₁ hClear hSize hTerm hr₁ hπ hTime ht0 hTerm' hg hR hrR hR' hz hzL
    n q x y r hr hθ U U' V μ Y ψ G hGap
  let V₀ (ω : Ω) := effectivePotential (cutoffGreen m (r^2) hm (pow_pos hr 2)) (U.operator ω)
  let Y₀ (ω : Ω) := R^6*(physicalHeatSmoothedKernel hθ (V₀ ω) (x,y)).re
  let G₀ := microscopicGaussianPairing φ W ε (coupling strength ε) ψ
  have hY : Y = Y₀ ∘ Prod.fst := by
    funext p
    change R^6*(physicalHeatSmoothedKernel hθ (ordinaryEffectivePath hm r U'.operator 0 p) (x,y)).re = _
    rw [ordinaryEffectivePath_eq_at_logRadius hm hr]
    have hRad : r*Real.exp 0 = r := by simp
    have hU : U'.operator p = U.operator p.1 := by
      rw [physicalScreeningOnSchedulePrefix_operator,physicalScreeningPrefixOperator_zero]
    have hK : cutoffGreen m ((r*Real.exp 0)^2) hm (pow_pos (mul_pos hr (Real.exp_pos 0)) 2) =
        cutoffGreen m (r^2) hm (pow_pos hr 2) := by
      congr 1
      simp
    change R^6*(physicalHeatSmoothedKernel hθ
      (effectivePotential (cutoffGreen m ((r*Real.exp 0)^2) hm
        (pow_pos (mul_pos hr (Real.exp_pos 0)) 2)) (U'.operator p)) (x,y)).re =
      R^6*(physicalHeatSmoothedKernel hθ
        (effectivePotential (cutoffGreen m (r^2) hm (pow_pos hr 2)) (U.operator p.1)) (x,y)).re
    rw [hU,hK]
  have hM : Measurable Y₀ := by
    have hV (f : UnitTorusL2) : Measurable (fun ω ↦ V₀ ω f) :=
      (U.measurable_effectiveAction m (r^2) hm (pow_pos hr 2) f).fst
    exact (Complex.continuous_re.measurable.comp
      ((innerSL ℂ (physicalHeatVector hθ x)).measurable.comp (hV (physicalHeatVector hθ y)))).const_mul _
  have hmG : Measurable G₀ := by
    have hEval : Continuous (fun p : C(UnitTorus, ℂ) × UnitTorus ↦ p.1 p.2) := continuous_eval
    have hN : Measurable (fun p : Ω × UnitTorus ↦ φ.sample W ε p.1 p.2) :=
      hEval.measurable.comp (((φ.measurable_sample W ε).comp measurable_fst).prodMk measurable_snd)
    have hF : Measurable (fun p : Ω × UnitTorus ↦ ψ p.2*(φ.sample W ε p.1 p.2).re) :=
      (ψ.continuous.measurable.comp measurable_snd).mul (Complex.continuous_re.measurable.comp hN)
    exact hF.stronglyMeasurable.integral_prod_right'.measurable.const_mul _
  have hμ := measurePreserving_physicalScreeningProductLaw_fst P (logCutoff ε) q
  have hC (p : Ω × (Fin n → UnitTorusCandidate)) :
      centeredKernelStatistic μ Y p-G p =
        centeredKernelStatistic P Y₀ p.1-G₀ p.1 := by
    rw [hY,centeredKernelStatistic_comp_measurePreserving hμ Y₀ hM]
  let E := {ω | B*z^2 < |centeredKernelStatistic P Y₀ ω-G₀ ω|}
  have hE : MeasurableSet E := measurableSet_lt measurable_const ((hM.sub_const _).sub hmG).abs
  have hEq : {ω | B*z^2 < |centeredKernelStatistic μ Y ω-G ω|} = Prod.fst ⁻¹' E := by
    ext p
    simp only [mem_setOf_eq,mem_preimage,E,hC]
  rw [hEq,Measure.real_def,hμ.measure_preimage hE.nullMeasurableSet]
  exact h W hε hε₁ hClear hSize hTerm hr₁ hπ hTime ht0 hTerm' hg hR hrR hR' hz hzL x y hGap

end FixedMass
