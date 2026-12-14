import FixedMass.PhysicalMarkedMixedTreeDerivative
import PAM4D.TaggedThirdRawClockRegularity

/-! Joint continuity of the marked free tree and its raw clock
derivative at a fixed positive observation heat time. -/

open Function MeasureTheory PAM4D Set
open scoped FixedMass ContinuousMap

noncomputable section
namespace FixedMass

local instance : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

theorem continuous_physicalMarkedMixedPlacement (markedFirst attachLeft : Bool) :
    Continuous (physicalMarkedMixedPlacement markedFirst attachLeft) := by
  apply continuous_pi
  intro i
  cases markedFirst <;> cases attachLeft <;> fin_cases i <;>
    first | exact continuous_id | exact continuous_const

set_option maxHeartbeats 1500000 in
private theorem physicalMarkedMixedTree_branch_joint_continuous {r₀ t : ℝ} (hr : 0 < r₀) (ht : 0 < t)
    (markedFirst attachLeft : Bool) :
    Continuous (fun p : ℝ × (Fin 3 → UnitTorus) =>
      compactRelativeMeasureSmoothing4 1 t (physicalMarkedMixedRaw (cutoffTime r₀ p.1) markedFirst attachLeft)
        (fun _ => 1) p.2) ∧
    Continuous (fun p : ℝ × (Fin 3 → UnitTorus) =>
      compactRelativeMeasureSmoothing4 1 t (physicalMarkedMixedRawDerivative (cutoffTime r₀ p.1) markedFirst attachLeft)
        (fun _ => 1) p.2) := by
  let Z := Fin 3 → UnitTorus
  let S := ℝ × Z
  let s (p : S) := cutoffTime r₀ p.1
  have hs : Continuous s := continuous_const.mul (Real.continuous_exp.comp (continuous_const.mul continuous_fst))
  have hs₀ (p : S) : 0 < s p := cutoffTime_pos hr p.1
  let g (p : S) (d : UnitTorus) := (compactDiagonalProfile4 1 t (p.2-physicalMarkedMixedPlacement markedFirst attachLeft (-d)):ℂ)
  have hQ : Continuous (fun z : Z => (compactDiagonalProfile4 1 t z:ℂ)) := by
    let M (z : Z) := (t,z)
    have hM : Continuous M := continuous_const.prodMk continuous_id
    let E := Ioi (0:ℝ) ×ˢ (univ : Set Z)
    have hCont : ContinuousOn (fun p : ℝ × Z => (compactDiagonalProfile4 1 p.1 p.2:ℂ)) E :=
      Complex.continuous_ofReal.comp_continuousOn wilsonCompactDiagonalProfile4_joint_continuousOn
    exact continuous_iff_continuousAt.mpr fun z =>
      ((hCont (M z) ⟨ht,mem_univ _⟩).continuousAt
        ((isOpen_Ioi.prod isOpen_univ).mem_nhds (show M z ∈ E from ⟨ht,mem_univ _⟩))).comp hM.continuousAt
  have hg : Continuous (uncurry g) :=
    hQ.comp ((continuous_snd.comp continuous_fst).sub
      ((continuous_physicalMarkedMixedPlacement markedFirst attachLeft).comp continuous_snd.neg))
  have hgC (p : S) : Continuous (g p) := by
    change Continuous ((uncurry g) ∘ (fun d : UnitTorus => (p,d)))
    exact hg.comp (continuous_const.prodMk continuous_id)
  let K (p : S) : C(UnitTorus,ℂ) := ⟨g p,hgC p⟩
  have hK : Continuous K := ContinuousMap.continuous_of_continuous_uncurry K hg
  let U := angledConvolutionPath4 1 (u := 1) (by simp) (by simp) 0
  let V := angledConvolutionConnector4 1 (u := 1) (by simp) (by simp) 0
  have hU : Continuous (U ∘ s) := continuous_iff_continuousAt.mpr fun p => by
    have h : HasDerivAt U (V (s p)) (s p) :=
      angledConvolutionPath4_hasDerivAt 1 (u := 1) (by simp) (by simp) 0 (hs₀ p)
    have hC := HasDerivAt.continuousAt (𝕜 := ℝ) (f := U) (f' := V (s p)) h
    exact ContinuousAt.comp (f := s) (x := p) hC hs.continuousAt
  have hV : Continuous (V ∘ s) := continuous_iff_continuousAt.mpr fun p => by
    have h : ContinuousAt V (s p) :=
      angledConvolutionConnector4_continuousAt 1 (u := 1) (by simp) (by simp) 0 (hs₀ p)
    exact ContinuousAt.comp (f := s) (x := p) h hs.continuousAt
  let E : C(UnitTorus,ℂ) →L[ℂ] ℂ := ContinuousMap.evalCLM ℂ (0 : UnitTorus)
  have hUC : Continuous (fun p => E (U (s p) (K p))) := E.continuous.comp (hU.clm_apply hK)
  have hVC : Continuous (fun p => (2*s p) • E (V (s p) (K p))) :=
    (continuous_const.mul hs).smul (E.continuous.comp (hV.clm_apply hK))
  have hEvalU (p : S) : E (U (s p) (K p)) = ∫ d : UnitTorus,angledHeatPath4 1 1 0 (s p) d*g p (0-d) := rfl
  have hEvalV (p : S) : E (V (s p) (K p)) = ∫ d : UnitTorus,angledHeatPathIntegrand4 1 1 0 (s p) d*g p (0-d) := rfl
  constructor
  · apply hUC.congr
    intro p
    let ψ (y : Z) := (compactDiagonalProfile4 1 t (p.2-y):ℂ)
    have hψ : Measurable ψ := Complex.continuous_ofReal.measurable.comp
      ((compactDiagonalProfile4_measurable 1 t).comp (measurable_const.sub measurable_id))
    rw [hEvalU]
    change (∫ d : UnitTorus,angledHeatPath4 1 1 0 (s p) d*g p (0-d)) =
      ∫ y,ψ y*1 ∂physicalMarkedMixedRaw (s p) markedFirst attachLeft
    rw [show (fun y => ψ y*1) = ψ from funext fun _ => mul_one _,physicalMarkedMixedRaw_test _ _ _ hψ]
    simp only [g,ψ,zero_sub,neg_neg]
  · apply hVC.congr
    intro p
    let ψ (y : Z) := (compactDiagonalProfile4 1 t (p.2-y):ℂ)
    have hψ : Measurable ψ := Complex.continuous_ofReal.measurable.comp
      ((compactDiagonalProfile4_measurable 1 t).comp (measurable_const.sub measurable_id))
    rw [hEvalV]
    change (2*s p) • (∫ d : UnitTorus,angledHeatPathIntegrand4 1 1 0 (s p) d*g p (0-d)) =
      ∫ y,ψ y*1 ∂physicalMarkedMixedRawDerivative (s p) markedFirst attachLeft
    rw [show (fun y => ψ y*1) = ψ from funext fun _ => mul_one _,physicalMarkedMixedRawDerivative_test (hs₀ p) _ _ hψ]
    simp only [g,ψ,zero_sub,neg_neg]

theorem physicalMarkedMixedTree_joint_continuous {r₀ t : ℝ} (hr : 0 < r₀) (ht : 0 < t)
    (markedFirst : Bool) :
    Continuous (fun p : ℝ × (Fin 3 → UnitTorus) =>
      physicalMarkedMixedTreeFixedHeat markedFirst t (cutoffTime r₀ p.1) p.2) ∧
    Continuous (fun p : ℝ × (Fin 3 → UnitTorus) =>
      physicalMarkedMixedTreeFixedHeatDerivative markedFirst t (cutoffTime r₀ p.1) p.2) := by
  let h₀ := physicalMarkedMixedTree_branch_joint_continuous hr ht markedFirst false
  let h₁ := physicalMarkedMixedTree_branch_joint_continuous hr ht markedFirst true
  exact ⟨h₀.1.add h₁.1,h₀.2.add h₁.2⟩

end FixedMass
