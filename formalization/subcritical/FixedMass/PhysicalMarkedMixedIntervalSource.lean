import FixedMass.PhysicalMarkedMixedTreeClockRegular
import FixedMass.PhysicalMarkedMixedGeneratorRegular
import FixedMass.PhysicalMarkedMixedGeneratorBound
import FixedMass.PhysicalMarkedZeroModeRegular
import FixedMass.PhysicalCumulantMassRegular

/-! The exact mixed defect source for the fixed-observation clock
integral, with both physical zero modes in the product derivative. -/

open Function MeasureTheory PAM4D Set
open scoped FixedMass Classical

noncomputable section
namespace FixedMass

local instance : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

def physicalMarkedMixedClockDefect {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω)
    {m r₀ t : ℝ} (hm : 0 < m) (ht : 0 < t) (U : Ω → UnitTorusOperator)
    (s : ℝ) (z : Fin 3 → UnitTorus) : ℂ :=
  let b (u : ℝ) := physicalArityFullMass P ht (ordinaryEffectivePath hm r₀ U u) 2
  let j := physicalMarkedClockMass P (r₀ := r₀) hm U
  physicalMarkedMixedDefectAtHeat (r₀ := r₀) P hm ht U b j s z

def physicalMarkedMixedClockDefectSource {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω)
    {m r₀ t : ℝ} (hm : 0 < m) (hr : 0 < r₀) (ht : 0 < t) (U : Ω → UnitTorusOperator)
    (s : ℝ) (z : Fin 3 → UnitTorus) : ℂ :=
  let τ := cutoffTime r₀ s
  let V := ordinaryEffectivePath hm r₀ U s
  let J (ω : Ω) := effectiveMarked (cutoffGreenLog m hm r₀ s) (U ω)
  let b := physicalArityFullMass P ht V 2
  let db := ∫ x : Fin 2 × Bool → UnitTorus,physicalFrozenCumulantGenerator P hm hr ht U x s
  let j := physicalMarkedClockMass P (r₀ := r₀) hm U s
  let dj := physicalMarkedClockMassDerivative P hm hr U s
  physicalMarkedMixedSourceAtHeat P ht V J (cutoffHeatLog m hr s) z -
    (b*j)*physicalMarkedMixedTreeFixedHeatDerivative true t τ z -
    (db*j+b*dj)*physicalMarkedMixedTreeFixedHeat true t τ z

set_option maxHeartbeats 1300000 in
theorem physicalMarkedMixedClockDefect_hasDerivAt {Ω : Type} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] {m r₀ t s d M D : ℝ}
    (hm : 0 < m) (hr : 0 < r₀) (ht : 0 < t) (hd : 0 < d) (hM : 0 ≤ M) (hD : 0 ≤ D)
    (U : Ω → UnitTorusOperator) (hU : ∀ ω, ‖U ω‖ ≤ M)
    (hApply : ∀ f, Measurable (fun ω => U ω f))
    (hI : ∀ u ∈ Metric.ball s d, ∀ ω, IsUnit (1-U ω*cutoffGreenLog m hm r₀ u))
    (hV : ∀ u ∈ Metric.ball s d, ∀ ω, ‖ordinaryEffectivePath hm r₀ U u ω‖ ≤ D)
    (hJ : ∀ u ∈ Metric.ball s d, ∀ ω, ‖effectiveMarked (cutoffGreenLog m hm r₀ u) (U ω)‖ ≤ D)
    (hH : ∀ u ∈ Metric.ball s d, ‖cutoffHeatLog m hr u‖ ≤ D) (z : Fin 3 → UnitTorus) :
    HasDerivAt (fun v => physicalMarkedMixedClockDefect (r₀ := r₀) P hm ht U v z)
      (physicalMarkedMixedClockDefectSource P hm hr ht U s z) s := by
  apply (physicalMarkedMixedPhysicalDefect_hasDerivAt P hm hr ht hd hM hD U hU hApply
    hI hV hJ hH z).congr_deriv
  simp only [physicalMarkedMixedClockDefectSource,physicalMarkedMixedGeneratorRemainderAtHeat,
    physicalMarkedClockMass,physicalMarkedClockMassDerivative,physicalMarkedOneGenerator]
  ring

set_option maxHeartbeats 2000000 in
theorem physicalMarkedMixedClockDefectSource_closedInterval_regular {Ω : Type} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] {m r₀ t a b M D : ℝ}
    (hm : 0 < m) (hr : 0 < r₀) (ht : 0 < t) (hM : 0 ≤ M) (hD : 0 ≤ D)
    (U : Ω → UnitTorusOperator) (hU : ∀ ω, ‖U ω‖ ≤ M)
    (hApply : ∀ f, Measurable (fun ω => U ω f))
    (hLocal : ∀ s ∈ Icc a b, ∃ d > 0,
      (∀ u ∈ Metric.ball s d, ∀ ω, IsUnit (1-U ω*cutoffGreenLog m hm r₀ u)) ∧
      (∀ u ∈ Metric.ball s d, ∀ ω, ‖ordinaryEffectivePath hm r₀ U u ω‖ ≤ D) ∧
      (∀ u ∈ Metric.ball s d, ∀ ω, ‖effectiveMarked (cutoffGreenLog m hm r₀ u) (U ω)‖ ≤ D) ∧
      (∀ u ∈ Metric.ball s d, ‖cutoffHeatLog m hr u‖ ≤ D)) :
    let F (z : Icc a b × (Fin 3 → UnitTorus)) := physicalMarkedMixedClockDefectSource P hm hr ht U z.1.1 z.2
    Measurable F ∧ ∃ C : ℝ, 0 ≤ C ∧ ∀ z, ‖F z‖ ≤ C := by
  intro F
  let S := Icc a b
  let Z := Fin 3 → UnitTorus
  let ρ (z : S × Z) : ℝ × Z := (z.1.1,z.2)
  let V := ordinaryEffectivePath hm r₀ U
  let J (s : ℝ) (ω : Ω) := effectiveMarked (cutoffGreenLog m hm r₀ s) (U ω)
  let H := cutoffHeatLog m hr
  let B (s : S) := physicalArityFullMass P ht (V s.1) 2
  let dB (s : S) := ∫ x : Fin 2 × Bool → UnitTorus,physicalFrozenCumulantGenerator P hm hr ht U x s.1
  let j (s : S) := physicalMarkedClockMass P (r₀ := r₀) hm U s.1
  let dj (s : S) := physicalMarkedClockMassDerivative P hm hr U s.1
  let W (p : ℝ × Z) := physicalMarkedMixedTreeFixedHeat true t (cutoffTime r₀ p.1) p.2
  let dW (p : ℝ × Z) := physicalMarkedMixedTreeFixedHeatDerivative true t (cutoffTime r₀ p.1) p.2
  let K (z : S × Z) := physicalMarkedMixedSourceAtHeat P ht (V z.1.1) (J z.1.1) (H z.1.1) z.2
  have hUnit (s : ℝ) (hs : s ∈ Icc a b) : ∀ ω, IsUnit (1-U ω*cutoffGreenLog m hm r₀ s) := by
    obtain ⟨d,hd,hI,_,_,_⟩ := hLocal s hs
    exact hI s (Metric.mem_ball_self hd)
  have hρ : Measurable ρ := (measurable_subtype_coe.comp measurable_fst).prodMk measurable_snd
  have ⟨hW,hdW⟩ := physicalMarkedMixedTree_joint_continuous hr ht true
  obtain ⟨hB,hdB,D₁,hD₁,hD₁b⟩ := physicalArityFullMass_closedInterval_regular 2 P hm hr ht hM hD U
    hU hApply (fun s hs => by
      obtain ⟨d,hd,hI,hV,_,hH⟩ := hLocal s hs
      exact ⟨d,hd,hI,hV,hH⟩)
  obtain ⟨hj,hdj,D₂,hD₂,hD₂b⟩ := physicalMarkedClockMass_closedInterval_regular P hm hr hM hD U hU hApply hLocal
  have hK : Measurable K :=
    measurable_physicalMarkedMixedSourceAtHeat_closedInterval P hm hr ht hM U hU hApply hUnit
  constructor
  · have hBm : Measurable (fun z : S × Z => B z.1) := hB.measurable.comp measurable_fst
    have hdBm : Measurable (fun z : S × Z => dB z.1) := hdB.comp measurable_fst
    have hjm : Measurable (fun z : S × Z => j z.1) := hj.measurable.comp measurable_fst
    have hdjm : Measurable (fun z : S × Z => dj z.1) := hdj.comp measurable_fst
    have hWm : Measurable (W ∘ ρ) := hW.measurable.comp hρ
    have hdWm : Measurable (dW ∘ ρ) := hdW.measurable.comp hρ
    change Measurable (fun z : S × Z => K z-(B z.1*j z.1)*dW (ρ z)-
      (dB z.1*j z.1+B z.1*dj z.1)*W (ρ z))
    exact (hK.sub ((hBm.mul hjm).mul hdWm)).sub (((hdBm.mul hjm).add (hBm.mul hdjm)).mul hWm)
  let T := Icc a b ×ˢ (univ : Set Z)
  have hT : IsCompact T := isCompact_Icc.prod isCompact_univ
  obtain ⟨w,hw⟩ := (hT.image hW.norm).bddAbove
  obtain ⟨dw,hdw⟩ := (hT.image hdW.norm).bddAbove
  obtain ⟨b₁,hb₁⟩ := (isCompact_range hB.norm).bddAbove
  obtain ⟨j₁,hj₁⟩ := (isCompact_range hj.norm).bddAbove
  obtain ⟨A,hA,hAB⟩ := exists_physicalMarkedMixedSourceAtHeat_uniform_bound ht hD
  let w₀ := max 0 w
  let dw₀ := max 0 dw
  let b₀ := max 0 b₁
  let j₀ := max 0 j₁
  have hw₀ : 0 ≤ w₀ := le_max_left _ _
  have hdw₀ : 0 ≤ dw₀ := le_max_left _ _
  have hb₀ : 0 ≤ b₀ := le_max_left _ _
  have hj₀ : 0 ≤ j₀ := le_max_left _ _
  refine ⟨A+b₀*j₀*dw₀+(D₁*j₀+b₀*D₂)*w₀,by positivity,?_⟩
  intro z
  obtain ⟨d,hd,hI,hV,hJ,hH⟩ := hLocal z.1.1 z.1.2
  have hs : z.1.1 ∈ Metric.ball z.1.1 d := Metric.mem_ball_self hd
  have hVm := measurable_ordinaryEffectivePath_apply hm hr U hM hU hApply (hI _ hs)
  have hJm (f : UnitTorusL2) : Measurable (fun ω => J z.1.1 ω f) := by
    change Measurable ((fun q : S × Ω => J q.1.1 q.2 f) ∘ fun ω : Ω => (z.1,ω))
    exact (measurable_effectiveMarkedPath_apply_closedInterval hm hr hM U hU hApply hUnit f).comp
      (measurable_const.prodMk measurable_id)
  have hKb : ‖K z‖ ≤ A := hAB P (V z.1.1) (J z.1.1) (H z.1.1) hVm hJm (hV _ hs) (hJ _ hs) (hH _ hs) z.2
  have hbb : ‖B z.1‖ ≤ b₀ := (hb₁ (mem_range_self z.1)).trans (le_max_right _ _)
  have hjb : ‖j z.1‖ ≤ j₀ := (hj₁ (mem_range_self z.1)).trans (le_max_right _ _)
  have hdBb : ‖dB z.1‖ ≤ D₁ := hD₁b z.1
  have hdjb : ‖dj z.1‖ ≤ D₂ := hD₂b z.1
  have hwb : ‖W (ρ z)‖ ≤ w₀ := (hw ⟨ρ z, ⟨z.1.2,mem_univ _⟩,rfl⟩).trans (le_max_right _ _)
  have hdwb : ‖dW (ρ z)‖ ≤ dw₀ := (hdw ⟨ρ z, ⟨z.1.2,mem_univ _⟩,rfl⟩).trans (le_max_right _ _)
  change ‖K z-(B z.1*j z.1)*dW (ρ z)-(dB z.1*j z.1+B z.1*dj z.1)*W (ρ z)‖ ≤ _
  refine (norm_sub_le _ _).trans (add_le_add ((norm_sub_le _ _).trans (add_le_add hKb ?_)) ?_)
  · simp only [norm_mul]
    gcongr
  · rw [norm_mul]
    refine mul_le_mul ?_ hwb (norm_nonneg _) (by positivity)
    exact (norm_add_le _ _).trans (by simp only [norm_mul]; gcongr)

end FixedMass
