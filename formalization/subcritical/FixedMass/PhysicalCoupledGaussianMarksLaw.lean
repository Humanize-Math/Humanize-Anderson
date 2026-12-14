import FixedMass.PhysicalCoupledHistoryMarks

/-! Joint measurability and conditional integration along the real
Gaussian coordinate of the two physical histories. -/

open Function MeasureTheory PAM4D ProbabilityTheory Set
open scoped BigOperators ENNReal FixedMass InnerProductSpace NNReal

noncomputable section
namespace FixedMass

local instance physicalCoupledGaussianMarksLaw_unitPeriod : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

private theorem measurableSet_activePattern_realJointFiber (s : ScreeningLocationStage)
    (m : ℝ) (hm : 0 < m) (U : ScreeningPotentialSection ℝ) (b : Fin s.count → Bool) :
    MeasurableSet {p : ℝ × (Fin s.count → ℝ) | s.activePattern m hm U p.1 p.2 = b} := by
  have hEq : {p : ℝ × (Fin s.count → ℝ) | s.activePattern m hm U p.1 p.2 = b} =
      {p | ∀ i, s.activePattern m hm U p.1 p.2 i = b i} := by
    ext p
    exact ⟨fun h i ↦ congrFun h i,funext⟩
  rw [hEq,Set.setOf_forall]
  apply MeasurableSet.iInter
  intro i
  let e (p : ℝ × (Fin s.count → ℝ)) := (p.1,s.centre i)
  have he : Measurable e := measurable_fst.prodMk measurable_const
  let E (p : ℝ × UnitTorus) := screeningEnergy m hm s.radius U p.1 p.2
  have hE : Measurable E := measurable_screeningEnergy m hm s.radius U
  let F (p : ℝ × (Fin s.count → ℝ)) := activationProbability s.radius.delta (E (e p))
  have hFM : Measurable F := (activationProbability_continuous s.radius.delta).measurable.comp (hE.comp he)
  have hMark : Measurable (fun p : ℝ × (Fin s.count → ℝ) ↦ p.2 i) :=
    (measurable_pi_apply i).comp measurable_snd
  cases hi : b i with
  | false =>
      change MeasurableSet {p : ℝ × (Fin s.count → ℝ) | decide (p.2 i ≤ F p) = false}
      simpa only [decide_eq_false_iff_not,not_le] using measurableSet_lt hFM hMark
  | true =>
      change MeasurableSet {p : ℝ × (Fin s.count → ℝ) | decide (p.2 i ≤ F p) = true}
      simpa only [decide_eq_true_eq] using measurableSet_le hMark hFM

namespace PhysicalCoupledLocationStage

theorem measurableSet_pattern_realJointFiber (s : PhysicalCoupledLocationStage)
    (m : ℝ) (hm : 0 < m) (U V : ScreeningPotentialSection ℝ) (b : s.Pattern) :
    MeasurableSet {p : ℝ × s.Marks | s.pattern m hm U V p.1 p.1 p.2 = b} := by
  let f (p : ℝ × s.Marks) := (p.1,p.2.1.1)
  let g (p : ℝ × s.Marks) := (p.1,p.2.1.2)
  let h (p : ℝ × s.Marks) := (p.1,p.2.2)
  have hf : Measurable f := measurable_fst.prodMk measurable_snd.fst.fst
  have hg : Measurable g := measurable_fst.prodMk measurable_snd.fst.snd
  have hh : Measurable h := measurable_fst.prodMk measurable_snd.snd
  have hL := hf (measurableSet_activePattern_realJointFiber s.leftPrivate m hm U b.1.1)
  have hR := hg (measurableSet_activePattern_realJointFiber s.rightPrivate m hm V b.1.2)
  have hC := hh (measurableSet_activePattern_realJointFiber s.common m hm U b.2)
  have hEq : {p : ℝ × s.Marks | s.pattern m hm U V p.1 p.1 p.2 = b} =
      (f ⁻¹' {p | s.leftPrivate.activePattern m hm U p.1 p.2 = b.1.1} ∩
        g ⁻¹' {p | s.rightPrivate.activePattern m hm V p.1 p.2 = b.1.2}) ∩
          h ⁻¹' {p | s.common.activePattern m hm U p.1 p.2 = b.2} := by
    rcases b with ⟨⟨b₀,b₁⟩,b₂⟩
    ext p
    simp only [pattern,mem_setOf_eq,Prod.mk.injEq,mem_inter_iff,mem_preimage,f,g,h]
  rw [hEq]
  exact (hL.inter hR).inter hC

theorem measurableSet_realizedHistory_realJointFiber (m : ℝ) (hm : 0 < m)
    (ss : List PhysicalCoupledLocationStage) (U V : ScreeningPotentialSection ℝ) (b : History ss) :
    MeasurableSet {p : ℝ × HistoryMarks ss | realizedHistory m hm p.1 p.1 ss U V p.2 = b} := by
  induction ss generalizing U V with
  | nil =>
      change Unit at b
      cases b
      simp [realizedHistory]
  | cons s ss ih =>
      let head (p : ℝ × HistoryMarks (s::ss)) := (p.1,p.2.1)
      let tail (p : ℝ × HistoryMarks (s::ss)) := (p.1,p.2.2)
      have hHead : Measurable head := measurable_fst.prodMk measurable_snd.fst
      have hTail : Measurable tail := measurable_fst.prodMk measurable_snd.snd
      let U' := U.advanceFixedPattern m hm s.left (Fin.addCases b.1.1.1 b.1.2)
      let V' := V.advanceFixedPattern m hm s.right (Fin.addCases b.1.1.2 b.1.2)
      have hM := hHead (s.measurableSet_pattern_realJointFiber m hm U V b.1)
      have hN := hTail (ih U' V' b.2)
      have hEq : {p : ℝ × HistoryMarks (s::ss) | realizedHistory m hm p.1 p.1 (s::ss) U V p.2 = b} =
          head ⁻¹' {p | s.pattern m hm U V p.1 p.1 p.2 = b.1} ∩
            tail ⁻¹' {p | realizedHistory m hm p.1 p.1 ss U' V' p.2 = b.2} := by
        ext p
        change p.2 ∈ {u : HistoryMarks (s::ss) | realizedHistory m hm p.1 p.1 (s::ss) U V u = b} ↔ _
        rw [realizedHistoryFiber_cons]
        rfl
      rw [hEq]
      exact hM.inter hN

/-- This expectation includes all activation decisions before integrating
their shared real Gaussian coordinate. -/
theorem integral_realizedHistory_gaussianMarks (m : ℝ) (hm : 0 < m)
    (ss : List PhysicalCoupledLocationStage) (U V : ScreeningPotentialSection ℝ)
    (v : ℝ≥0) (F : ℝ → History ss → ℂ)
    (hInt : Integrable (fun p : ℝ × HistoryMarks ss ↦ F p.1 (realizedHistory m hm p.1 p.1 ss U V p.2))
      ((gaussianReal 0 v).prod (historyMarkLaw ss))) :
    (∫ p : ℝ × HistoryMarks ss, F p.1 (realizedHistory m hm p.1 p.1 ss U V p.2)
      ∂(gaussianReal 0 v).prod (historyMarkLaw ss)) =
      ∫ t, (∑ b : History ss, (historyWeight m hm t t ss U V b : ℂ)*F t b) ∂gaussianReal 0 v := by
  rw [integral_prod _ hInt]
  apply integral_congr_ae
  exact ae_of_all _ fun t ↦ by
    simpa only [Complex.real_smul] using integral_realizedHistory m hm t t ss U V (F t)

theorem measurable_realizedHistory_phase (m : ℝ) (hm : 0 < m)
    (ss : List PhysicalCoupledLocationStage) (U V : ScreeningPotentialSection ℝ)
    (F : ℝ → History ss → ℂ) (hF : ∀ b, Measurable (fun t ↦ F t b)) :
    Measurable (fun p : ℝ × HistoryMarks ss ↦ F p.1 (realizedHistory m hm p.1 p.1 ss U V p.2)) := by
  classical
  let Z (p : ℝ × HistoryMarks ss) := realizedHistory m hm p.1 p.1 ss U V p.2
  let S (b : History ss) := {p | Z p = b}
  let H (b : History ss) := (S b).indicator (fun p ↦ F p.1 b)
  have hH (b : History ss) : Measurable (H b) :=
    ((hF b).comp measurable_fst).indicator (measurableSet_realizedHistory_realJointFiber m hm ss U V b)
  have hEq (p : ℝ × HistoryMarks ss) : (∑ b : History ss, H b p) = F p.1 (Z p) := by
    rw [Finset.sum_eq_single (Z p)]
    · exact indicator_of_mem (show p ∈ S (Z p) from rfl) _
    · intro b _ hb
      exact indicator_of_not_mem (show p ∉ S b from fun h ↦ hb h.symm) _
    · exact fun h ↦ (h (Finset.mem_univ _)).elim
  have h := Finset.measurable_sum (Finset.univ : Finset (History ss)) (fun b _ ↦ hH b)
  rw [← funext hEq]
  exact h

theorem integral_realizedHistory_gaussianMarks_of_bounded (m : ℝ) (hm : 0 < m)
    (ss : List PhysicalCoupledLocationStage) (U V : ScreeningPotentialSection ℝ)
    (v : ℝ≥0) (F : ℝ → History ss → ℂ)
    (hF : ∀ b, Measurable (fun t ↦ F t b)) {B : ℝ} (hB : ∀ t b, ‖F t b‖ ≤ B) :
    (∫ p : ℝ × HistoryMarks ss, F p.1 (realizedHistory m hm p.1 p.1 ss U V p.2)
      ∂(gaussianReal 0 v).prod (historyMarkLaw ss)) =
      ∫ t, (∑ b : History ss, (historyWeight m hm t t ss U V b : ℂ)*F t b) ∂gaussianReal 0 v :=
  integral_realizedHistory_gaussianMarks m hm ss U V v F
    ((integrable_const B).mono' (measurable_realizedHistory_phase m hm ss U V F hF).aestronglyMeasurable
      (ae_of_all _ fun p ↦ hB p.1 _))

theorem integral_realizedHistory_gaussianMarks_density (m : ℝ) (hm : 0 < m)
    (ss : List PhysicalCoupledLocationStage) (U V : ScreeningPotentialSection ℝ)
    (v : ℝ≥0) (hv : v ≠ 0) (F : ℝ → History ss → ℂ)
    (hF : ∀ b, Measurable (fun t ↦ F t b)) {B : ℝ} (hB : ∀ t b, ‖F t b‖ ≤ B) :
    (∫ p : ℝ × HistoryMarks ss, F p.1 (realizedHistory m hm p.1 p.1 ss U V p.2)
      ∂(gaussianReal 0 v).prod (historyMarkLaw ss)) =
      ∫ t, ∑ b : History ss, ((gaussianPDFReal 0 v t*historyWeight m hm t t ss U V b : ℝ) : ℂ)*F t b := by
  rw [integral_realizedHistory_gaussianMarks_of_bounded m hm ss U V v F hF hB,
    integral_gaussianReal_eq_integral_smul hv]
  apply integral_congr_ae
  exact ae_of_all _ fun t ↦ by
    change (gaussianPDFReal 0 v t) •
      (∑ b : History ss, (historyWeight m hm t t ss U V b : ℂ)*F t b) = _
    rw [Complex.real_smul,Finset.mul_sum]
    simp only [Complex.ofReal_mul,mul_assoc]

end PhysicalCoupledLocationStage
end FixedMass
