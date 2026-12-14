import FixedMass.PhysicalCoupledMarksMeasurable

/-! Both marginal paths of a conditional coupled mark array use valid
uniform marks almost everywhere. -/

open Filter Function MeasureTheory PAM4D Set
open scoped BigOperators ENNReal

namespace FixedMass
noncomputable section
namespace PhysicalCoupledLocationStage

private theorem ae_all_uniform_pi_mem {n : ℕ} :
    ∀ᵐ u ∂(Measure.pi fun _ : Fin n ↦ ActivationDecisionTree.uniformMark),
      ∀ i, u i ∈ Icc (0 : ℝ) 1 := by
  have h : ∀ᵐ u ∂ActivationDecisionTree.uniformMark, u ∈ Icc (0 : ℝ) 1 :=
    ae_restrict_mem measurableSet_Icc
  exact ae_all_iff.mpr fun i ↦
    Measure.tendsto_eval_ae_ae (μ := fun _ : Fin n ↦ ActivationDecisionTree.uniformMark) (i := i) h

theorem ae_historyMarks_both_valid (ss : List PhysicalCoupledLocationStage) :
    ∀ᵐ u ∂historyMarkLaw ss,
      screeningLocationAllMarksInUnitInterval (ss.map left) (leftHistoryMarks ss u) ∧
      screeningLocationAllMarksInUnitInterval (ss.map right) (rightHistoryMarks ss u) := by
  induction ss with
  | nil => exact ae_of_all _ fun _ ↦ ⟨trivial,trivial⟩
  | cons s ss ih =>
      let μₗ := Measure.pi fun _ : Fin s.leftCount ↦ ActivationDecisionTree.uniformMark
      let μᵣ := Measure.pi fun _ : Fin s.rightCount ↦ ActivationDecisionTree.uniformMark
      let μc := Measure.pi fun _ : Fin s.commonCount ↦ ActivationDecisionTree.uniformMark
      letI : IsProbabilityMeasure μₗ := Measure.pi.instIsProbabilityMeasure _
      letI : IsProbabilityMeasure μᵣ := Measure.pi.instIsProbabilityMeasure _
      letI : IsProbabilityMeasure μc := Measure.pi.instIsProbabilityMeasure _
      have hₗ : ∀ᵐ u ∂μₗ, ∀ i, u i ∈ Icc (0 : ℝ) 1 := ae_all_uniform_pi_mem
      have hᵣ : ∀ᵐ u ∂μᵣ, ∀ i, u i ∈ Icc (0 : ℝ) 1 := ae_all_uniform_pi_mem
      have hc : ∀ᵐ u ∂μc, ∀ i, u i ∈ Icc (0 : ℝ) 1 := ae_all_uniform_pi_mem
      have hStage : ∀ᵐ u ∂s.markLaw, (∀ i, u.1.1 i ∈ Icc (0 : ℝ) 1) ∧
          (∀ i, u.1.2 i ∈ Icc (0 : ℝ) 1) ∧ (∀ i, u.2 i ∈ Icc (0 : ℝ) 1) := by
        change ∀ᵐ u ∂(μₗ.prod μᵣ).prod μc, _
        have hBoth : ∀ᵐ u ∂μₗ.prod μᵣ,
            (∀ i, u.1 i ∈ Icc (0 : ℝ) 1) ∧ (∀ i, u.2 i ∈ Icc (0 : ℝ) 1) :=
          (Measure.quasiMeasurePreserving_fst.ae hₗ).and (Measure.quasiMeasurePreserving_snd.ae hᵣ)
        filter_upwards [Measure.quasiMeasurePreserving_fst.ae hBoth,Measure.quasiMeasurePreserving_snd.ae hc] with u hu hv
        exact ⟨hu.1,hu.2,hv⟩
      change ∀ᵐ u ∂s.markLaw.prod (historyMarkLaw ss), _
      filter_upwards [Measure.quasiMeasurePreserving_fst.ae hStage,Measure.quasiMeasurePreserving_snd.ae ih]
        with u hu hTail
      have hL (i : Fin s.left.count) : Fin.addCases u.1.1.1 u.1.2 i ∈ Icc (0 : ℝ) 1 := by
        refine Fin.addCases (fun j ↦ ?_) (fun j ↦ ?_) i
        · rw [Fin.addCases_left]; exact hu.1 j
        · rw [Fin.addCases_right]; exact hu.2.2 j
      have hR (i : Fin s.right.count) : Fin.addCases u.1.1.2 u.1.2 i ∈ Icc (0 : ℝ) 1 := by
        refine Fin.addCases (fun j ↦ ?_) (fun j ↦ ?_) i
        · rw [Fin.addCases_left]; exact hu.2.1 j
        · rw [Fin.addCases_right]; exact hu.2.2 j
      exact ⟨⟨hL,hTail.1⟩,⟨hR,hTail.2⟩⟩

end PhysicalCoupledLocationStage
end
end FixedMass
