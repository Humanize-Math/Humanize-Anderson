import FixedMass.PhysicalThirdDefectDerivative
import FixedMass.PhysicalGeneratorMeasurable
import FixedMass.PhysicalCumulantMassRegular
import PAM4D.TaggedThirdRawClockRegularity

/-! The exact fixed-observation third defect and its jointly measurable
derivative on a closed interval of the frozen screened path. -/

open Function MeasureTheory PAM4D Set
open scoped FixedMass Classical

noncomputable section
namespace FixedMass

local instance : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

theorem physicalThirdTree_joint_continuous {r₀ t : ℝ} (hr : 0 < r₀) (ht : 0 < t) :
    Continuous (fun p : ℝ × (Fin 5 → UnitTorus) ↦ physicalThirdTreeAtHeat t (cutoffTime r₀ p.1) p.2) ∧
      Continuous (fun p : ℝ × (Fin 5 → UnitTorus) ↦
        physicalThirdTreeDerivativeAtHeat t (cutoffTime r₀ p.1) p.2) := by
  let Z := ℝ × (Fin 5 → UnitTorus)
  have hτ : Continuous (fun p : Z ↦ cutoffTime r₀ p.1) :=
    (continuous_const (y := r₀^2)).mul (Real.continuous_exp.comp
      ((continuous_const (y := (2 : ℝ))).mul (continuous_fst : Continuous (Prod.fst : Z → ℝ))))
  have h (q : Fin 3) (flip : Bool) :=
    taggedFreeThirdSmoothing4_joint_continuous (L := 1) (fun p : Z ↦ cutoffTime r₀ p.1)
      (fun _ ↦ t) (fun p ↦ p.2) hτ continuous_const continuous_snd
      (fun p ↦ cutoffTime_pos hr p.1) (fun _ ↦ ht) q flip
  exact ⟨continuous_finset_sum _ (fun q _ ↦ (h q false).1.add (h q true).1),
    continuous_finset_sum _ (fun q _ ↦ (h q false).2.add (h q true).2)⟩

def physicalThirdDefectAtHeat {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω)
    {m r₀ t : ℝ} (hm : 0 < m) (ht : 0 < t) (U : Ω → UnitTorusOperator)
    (s : ℝ) (z : Fin 5 → UnitTorus) : ℂ :=
  let V := ordinaryEffectivePath hm r₀ U s
  let b := physicalArityFullMass P ht V 2
  physicalRelativeCumulant P ht (fun _ : Fin 3 ↦ V) taggedThirdCompleteEndpointOrder4.symm z -
    b^2*physicalThirdTreeAtHeat t (cutoffTime r₀ s) z

def physicalThirdDefectSourceAtHeat {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω)
    {m r₀ t : ℝ} (hm : 0 < m) (hr : 0 < r₀) (ht : 0 < t) (U : Ω → UnitTorusOperator)
    (s : ℝ) (z : Fin 5 → UnitTorus) : ℂ :=
  let V := ordinaryEffectivePath hm r₀ U s
  let b := physicalArityFullMass P ht V 2
  let db := ∫ x : Fin 2 × Bool → UnitTorus,physicalFrozenCumulantGenerator P hm hr ht U x s
  let x := Fin.cons (α := fun _ ↦ UnitTorus) 0 z ∘ taggedThirdCompleteEndpointOrder4.symm
  physicalFrozenCumulantGenerator P hm hr ht U x s -
    b^2*physicalThirdTreeDerivativeAtHeat t (cutoffTime r₀ s) z -
    2*b*db*physicalThirdTreeAtHeat t (cutoffTime r₀ s) z

set_option maxHeartbeats 2600000 in
theorem physicalThirdDefectSourceAtHeat_closedInterval_measurable_bounded {Ω : Type} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] {m r₀ t a b M D : ℝ}
    (hm : 0 < m) (hr : 0 < r₀) (ht : 0 < t) (hM : 0 ≤ M) (hD : 0 ≤ D)
    (U : Ω → UnitTorusOperator) (hU : ∀ ω, ‖U ω‖ ≤ M)
    (hApply : ∀ f, Measurable (fun ω ↦ U ω f))
    (hLocal : ∀ s ∈ Icc a b, ∃ d > 0,
      (∀ u ∈ Metric.ball s d, ∀ ω, IsUnit (1 - U ω*cutoffGreenLog m hm r₀ u)) ∧
      (∀ u ∈ Metric.ball s d, ∀ ω, ‖ordinaryEffectivePath hm r₀ U u ω‖ ≤ D) ∧
      (∀ u ∈ Metric.ball s d, ‖cutoffHeatLog m hr u‖ ≤ D)) :
    let F (z : Icc a b × (Fin 5 → UnitTorus)) := physicalThirdDefectSourceAtHeat P hm hr ht U z.1.1 z.2
    Measurable F ∧ ∃ C : ℝ, 0 ≤ C ∧ ∀ z, ‖F z‖ ≤ C := by
  intro F
  let Z := Fin 5 → UnitTorus
  let S := Icc a b
  let V := ordinaryEffectivePath hm r₀ U
  let B (s : ℝ) := physicalArityFullMass P ht (V s) 2
  let J (s : ℝ) := ∫ x : Fin 2 × Bool → UnitTorus,physicalFrozenCumulantGenerator P hm hr ht U x s
  let W (p : ℝ × Z) := physicalThirdTreeAtHeat t (cutoffTime r₀ p.1) p.2
  let dW (p : ℝ × Z) := physicalThirdTreeDerivativeAtHeat t (cutoffTime r₀ p.1) p.2
  have hUnit (s : ℝ) (hs : s ∈ Icc a b) : ∀ ω, IsUnit (1 - U ω*cutoffGreenLog m hm r₀ s) := by
    obtain ⟨d,hd,h,_,_⟩ := hLocal s hs
    exact h s (Metric.mem_ball_self hd)
  obtain ⟨hB,hJ,C,hC,hCb⟩ := physicalArityFullMass_closedInterval_regular 2 P hm hr ht hM hD U
    hU hApply hLocal
  have hW := physicalThirdTree_joint_continuous hr ht
  let ρ (z : S × Z) : ℝ × Z := (z.1.1,z.2)
  have hρ : Measurable ρ := (measurable_subtype_coe.comp measurable_fst).prodMk measurable_snd
  let E (z : Z) := Fin.cons (α := fun _ ↦ UnitTorus) 0 z ∘ taggedThirdCompleteEndpointOrder4.symm
  have hE : Measurable E := measurable_pi_lambda _ fun j ↦ by
    change Measurable (fun z : Z ↦ Fin.cons (α := fun _ ↦ UnitTorus) 0 z
      (taggedThirdCompleteEndpointOrder4.symm j))
    cases taggedThirdCompleteEndpointOrder4.symm j using Fin.cases with
    | zero => simp only [Fin.cons_zero]; exact measurable_const
    | succ k => simp only [Fin.cons_succ]; exact measurable_pi_apply k
  have hGen : Measurable (fun z : S × Z ↦ physicalFrozenCumulantGenerator P hm hr ht U (E z.2) z.1.1) := by
    change Measurable ((fun z : S × (Fin 3 × Bool → UnitTorus) ↦
      physicalFrozenCumulantGenerator P hm hr ht U z.2 z.1.1) ∘ fun z : S × Z ↦ (z.1,E z.2))
    exact (measurable_physicalFrozenCumulantGenerator_closedInterval (I := Fin 3) P hm hr ht hM U
      hU hApply hUnit).comp (measurable_fst.prodMk (hE.comp measurable_snd))
  have hBm : Measurable (fun z : S × Z ↦ B z.1.1) := hB.measurable.comp measurable_fst
  have hJm : Measurable (fun z : S × Z ↦ J z.1.1) := hJ.comp measurable_fst
  constructor
  · have hWm : Measurable (W ∘ ρ) := hW.1.measurable.comp hρ
    have hdWm : Measurable (dW ∘ ρ) := hW.2.measurable.comp hρ
    change Measurable (fun z : S × Z ↦ physicalFrozenCumulantGenerator P hm hr ht U (E z.2) z.1.1 -
      B z.1.1^2*dW (ρ z) - 2*B z.1.1*J z.1.1*W (ρ z))
    have h₁ : Measurable (fun z : S × Z ↦ B z.1.1 ^ 2*dW (ρ z)) := (hBm.pow_const 2).mul hdWm
    have h₂ : Measurable (fun z : S × Z ↦ 2*B z.1.1*J z.1.1*W (ρ z)) :=
      (((measurable_const (a := (2 : ℂ))).mul hBm).mul hJm).mul hWm
    exact (hGen.sub h₁).sub h₂
  obtain ⟨A,hA,hAB⟩ := exists_physicalGenerator_uniform_bound (Fin 3) ht hD
  let T := Icc a b ×ˢ (univ : Set Z)
  have hT : IsCompact T := isCompact_Icc.prod isCompact_univ
  obtain ⟨L,hL⟩ := (hT.image hW.1.norm).bddAbove
  obtain ⟨N,hN⟩ := (hT.image hW.2.norm).bddAbove
  obtain ⟨M',hM'⟩ := (isCompact_range hB.norm).bddAbove
  let M₀ := max 0 M'
  let L₀ := max 0 L
  let N₀ := max 0 N
  have hM₀ : 0 ≤ M₀ := le_max_left _ _
  have hL₀ : 0 ≤ L₀ := le_max_left _ _
  have hN₀ : 0 ≤ N₀ := le_max_left _ _
  refine ⟨A+M₀^2*N₀+2*M₀*C*L₀,by positivity,?_⟩
  intro z
  obtain ⟨d,hd,hU',hV',hT'⟩ := hLocal z.1 z.1.2
  have hs : z.1.1 ∈ Metric.ball z.1.1 d := Metric.mem_ball_self hd
  have hVm := measurable_ordinaryEffectivePath_apply hm hr U hM hU hApply (hU' z.1.1 hs)
  have hGenB {I : Type} [Fintype I] {c : ℝ}
      (h : ∀ x : I × Bool → UnitTorus, ‖∑ i : I,physicalHeatCumulant P ht
        (ordinaryGeneratorSlots (V z.1.1) (cutoffHeatLog m hr z.1.1) i) x‖ ≤ c)
      (x : I × Bool → UnitTorus) : ‖physicalFrozenCumulantGenerator P hm hr ht U x z.1.1‖ ≤ c := by
    rw [physicalFrozenCumulantGenerator_eq_sum_generatorSlots]
    exact h x
  have hGen₃ := hGenB (hAB P (V z.1.1) _ (hT' _ hs) hVm (hV' _ hs)) (E z.2)
  have hJb : ‖J z.1.1‖ ≤ C := hCb z.1
  have hMb : ‖B z.1.1‖ ≤ M₀ := (hM' (mem_range_self z.1)).trans (le_max_right _ _)
  have hLb : ‖W (ρ z)‖ ≤ L₀ := (hL ⟨ρ z, ⟨z.1.2,mem_univ _⟩, rfl⟩).trans (le_max_right _ _)
  have hNb : ‖dW (ρ z)‖ ≤ N₀ := (hN ⟨ρ z, ⟨z.1.2,mem_univ _⟩, rfl⟩).trans (le_max_right _ _)
  change ‖physicalFrozenCumulantGenerator P hm hr ht U (E z.2) z.1.1 -
    B z.1.1^2*dW (ρ z) - 2*B z.1.1*J z.1.1*W (ρ z)‖ ≤ _
  refine (norm_sub_le _ _).trans (add_le_add ((norm_sub_le _ _).trans (add_le_add hGen₃ ?_)) ?_)
  · rw [norm_mul,norm_pow]
    exact mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) hMb 2) hNb (norm_nonneg _) (sq_nonneg _)
  · simp only [norm_mul,Complex.norm_ofNat]
    gcongr

end FixedMass
