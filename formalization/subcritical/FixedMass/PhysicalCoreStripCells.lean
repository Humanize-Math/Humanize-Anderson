import FixedMass.RegionalPhysicalKernelBounds
import FixedMass.PhysicalHeatKernelCellAssembly

/-! Literal cells and localized box sums for the linear coarse field
in v9, §5.1. The source mask is a measurable mesh cell inside its
enclosing ball. -/

open Filter Function MeasureTheory PAM4D ProbabilityTheory Set
open scoped BigOperators FixedMass

noncomputable section
namespace FixedMass

local instance : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

structure PhysicalCoarseCell (r : ℝ) (ψ : C(UnitTorus × UnitTorus, ℝ)) where
  centre : UnitTorus
  source : Set UnitTorus
  measurable_source : MeasurableSet source
  subset_ball : source ⊆ Metric.closedBall centre (r/2)
  weight : ℝ
  weight_nonneg : 0 ≤ weight
  norm_test_le : ∀ p : UnitTorus × UnitTorus, p.1 ∈ source → ‖ψ p‖ ≤ weight

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {n : ℕ}

def PhysicalCoarseCell.retainedRegion {r : ℝ} {ψ : C(UnitTorus × UnitTorus, ℝ)}
    (c : PhysicalCoarseCell r ψ) (M ε : ℝ) (φ : UnitTorusMollifier) : Set UnitTorus :=
  Metric.closedBall c.centre (M + ε*φ.radius)

theorem PhysicalCoarseCell.measurable_retainedRegion {r : ℝ} {ψ : C(UnitTorus × UnitTorus, ℝ)}
    (c : PhysicalCoarseCell r ψ) (M ε : ℝ) (φ : UnitTorusMollifier) : MeasurableSet (c.retainedRegion M ε φ) :=
  Metric.isClosed_closedBall.measurableSet

def PhysicalCoarseCell.regionalValue {m B ε α r M : ℝ} {ψ : C(UnitTorus × UnitTorus, ℝ)}
    (c : PhysicalCoarseCell r ψ) (hM : 0 ≤ M) (φ : UnitTorusMollifier)
    (W : WhiteNoiseLaw (volume : Measure UnitTorus) P)
    (hm : 0 < m) (hB : 0 ≤ B) (hε : 0 < ε) (hα : 0 < α) (hr : 0 < r)
    (strength counterterm L : ℝ) (q : Fin n → ScreeningRadius) (b : ℝ) :
    (Ω × (Fin n → UnitTorusCandidate)) → ℝ :=
  let E := Metric.closedBall c.centre M
  letI : Nonempty E := ⟨⟨c.centre,Metric.mem_closedBall_self hM⟩⟩
  let A := c.retainedRegion M ε φ
  let hA := c.measurable_retainedRegion M ε φ
  regionalPhysicalKernelCellAverageOn φ W hm hB hε hα hr strength counterterm L q E A hA
    (fun _ ↦ A) (fun _ ↦ hA) ψ c.source b ∘ screeningRegionalInput φ W hε E A hA (fun _ ↦ A)

theorem PhysicalCoarseCell.measurable_regionalValue {m B ε α r M : ℝ} {ψ : C(UnitTorus × UnitTorus, ℝ)}
    (c : PhysicalCoarseCell r ψ) (hM : 0 ≤ M) (φ : UnitTorusMollifier)
    (W : WhiteNoiseLaw (volume : Measure UnitTorus) P)
    (hm : 0 < m) (hB : 0 ≤ B) (hε : 0 < ε) (hα : 0 < α) (hr : 0 < r)
    (strength counterterm L : ℝ) (q : Fin n → ScreeningRadius) (b : ℝ) :
    Measurable (c.regionalValue hM φ W hm hB hε hα hr strength counterterm L q b) := by
  let E := Metric.closedBall c.centre M
  letI : Nonempty E := ⟨⟨c.centre,Metric.mem_closedBall_self hM⟩⟩
  let A := c.retainedRegion M ε φ
  let hA := c.measurable_retainedRegion M ε φ
  exact (measurable_regionalPhysicalKernelCellAverageOn φ W hm hB hε hα hr strength counterterm L q
    E A hA (fun _ ↦ A) (fun _ ↦ hA) ψ c.source b).comp
      (measurable_screeningRegionalInput φ W hε E A hA (fun _ ↦ A) (fun _ ↦ hA))

set_option maxHeartbeats 1500000 in
theorem exists_physicalCoarseCell_regionalValue_bounds {m δ α : ℝ}
    (hm : 0 < m) (hδ : 0 < δ) (hα : 0 < α) :
    ∃ C γ : ℝ, 0 ≤ C ∧ 0 < γ ∧
      ∀ {n : ℕ} (φ : UnitTorusMollifier) (W : WhiteNoiseLaw (volume : Measure UnitTorus) P)
      {B ε r R M b : ℝ} (hB : 0 ≤ B) (hε : 0 < ε) (hr : 0 < r) (hM : 0 ≤ M),
      r ≤ 1 → 2 * Real.pi * r ≤ 1 → 4 * (α * r ^ 2) ≤ 1 → r ≤ R / (32 * Real.pi) →
      0 ≤ b → r / 2 + b*r ≤ R / (32 * Real.pi) →
      ∀ (strength counterterm L : ℝ) (q : Fin n → ScreeningRadius),
      R + screeningScheduleInputReach q ≤ M →
      let μ := physicalScreeningProductLaw P L q
      let U := physicalScreeningOnProduct m hm
        (clampedScreeningInitial hB strength ε counterterm (φ.sample W ε) (φ.measurable_sample W ε)) q
      (∀ᵐ p ∂μ, physicalScreeningGapAt m hm hr δ (U.operator p)) →
      ∀ {ψ : C(UnitTorus × UnitTorus, ℝ)} (c : PhysicalCoarseCell r ψ),
      let G := c.regionalValue hM φ W hm hB hε hα hr strength counterterm L q b
      let K := cutoffGreen m (r ^ 2) hm (pow_pos hr 2)
      let F := physicalFullKernelCellPairing (mul_pos hα (sq_pos_of_pos hr))
        (fun p ↦ effectivePotential K (U.operator p)) ψ c.source
      (∀ᵐ p ∂μ, |G p| ≤ c.weight * C * (2*b)^4 * r^2) ∧
      ∀ᵐ p ∂μ, |F p - G p| ≤ c.weight * C * r^2 * (Real.exp (-γ*b) + (2*b)^4 * Real.exp (-γ*(R/r))) := by
  obtain ⟨C₀,hC₀,hAmplitude⟩ := exists_abs_regionalPhysicalKernelCellAverageOn_le (P := P) hm hδ hα
  obtain ⟨C₁,γ,hC₁,hγ,hError⟩ := exists_regionalPhysicalKernelCellAverageOn_full_error (P := P) hm hδ hα
  let C := max C₀ C₁
  have hC : 0 ≤ C := hC₀.trans (le_max_left _ _)
  refine ⟨C,γ,hC,hγ,?_⟩
  intro n φ W B ε r R M b hB hε hr hM hr₁ hπr hTime hRadius hb hBoth strength counterterm L q hReach
    μ U hGap ψ c G K F
  let E := Metric.closedBall c.centre M
  letI : Nonempty E := ⟨⟨c.centre,Metric.mem_closedBall_self hM⟩⟩
  let A := c.retainedRegion M ε φ
  let hA := c.measurable_retainedRegion M ε φ
  have hAC (i : Fin n) : Metric.closedBall c.centre (R + screeningScheduleCentreReach q i) ⊆ A :=
    Metric.closedBall_subset_closedBall (((add_le_add_left (screeningScheduleCentreReach_le_inputReach q i) R).trans hReach).trans
      (le_add_of_nonneg_right (mul_nonneg hε.le φ.radius_nonneg)))
  have hAmp := hAmplitude φ W hB hε hr hr₁ hπr hTime strength counterterm L q E A hA (fun _ ↦ A) (fun _ ↦ hA)
    hGap ψ c.centre c.source c.measurable_source c.subset_ball hb c.weight_nonneg c.norm_test_le
  have hErr := hError φ W hB hε hr hr₁ hπr hTime hRadius hb hBoth strength counterterm L q c.centre hReach
    A hA (fun _ hx ↦ hx) (fun _ ↦ A) (fun _ ↦ hA) hAC hGap ψ c.source c.measurable_source c.subset_ball
      c.weight c.weight_nonneg c.norm_test_le
  refine ⟨hAmp.mono (fun p hp ↦ hp.trans ?_), hErr.mono (fun p hp ↦ hp.trans ?_)⟩
  · have hw := c.weight_nonneg
    gcongr
    exact le_max_left _ _
  · have hw := c.weight_nonneg
    gcongr
    exact le_max_right _ _

set_option maxHeartbeats 1500000 in
theorem iIndepFun_physicalCoarseCell_regionalBoxSums
    {J : Type*} {I : J → Type*} [∀ j, Fintype (I j)]
    {m B ε α r M : ℝ} {ψ : C(UnitTorus × UnitTorus, ℝ)}
    (c : ∀ j, I j → PhysicalCoarseCell r ψ) (hM : 0 ≤ M) (φ : UnitTorusMollifier)
    (W : WhiteNoiseLaw (volume : Measure UnitTorus) P)
    (hm : 0 < m) (hB : 0 ≤ B) (hε : 0 < ε) (hα : 0 < α) (hr : 0 < r)
    (strength counterterm L : ℝ) (q : Fin n → ScreeningRadius) (b : ℝ)
    (hDis : Pairwise fun i j ↦ Disjoint (⋃ k, (c i k).retainedRegion M ε φ) (⋃ k, (c j k).retainedRegion M ε φ)) :
    iIndepFun (fun j p ↦ ∑ i, (c j i).regionalValue hM φ W hm hB hε hα hr strength counterterm L q b p)
      (physicalScreeningProductLaw P L q) := by
  let E (j : J) (i : I j) := Metric.closedBall (c j i).centre M
  letI : ∀ j i, Nonempty (E j i) := fun j i ↦ ⟨⟨(c j i).centre,Metric.mem_closedBall_self hM⟩⟩
  let A (j : J) (i : I j) := (c j i).retainedRegion M ε φ
  let A' (j : J) := ⋃ i, A j i
  have hA (j : J) (i : I j) : MeasurableSet (A j i) := (c j i).measurable_retainedRegion M ε φ
  have hA' (j : J) : MeasurableSet (A' j) := MeasurableSet.iUnion (hA j)
  have hSub (j : J) (i : I j) : A j i ⊆ A' j := subset_iUnion _ i
  have h := iIndepFun_grouped_regionalPhysicalKernelCellAveragesOn φ W hm hB hε hα hr strength counterterm L q
    E A hA A' hSub hDis (fun j i _ ↦ A j i) (fun j i _ ↦ hA j i) (fun j _ ↦ A' j)
    (fun j _ ↦ hA' j) (fun j i _ ↦ hSub j i) (fun _ _ hij _ ↦ hDis hij)
    (fun _ _ ↦ ψ) (fun j i ↦ (c j i).source) (fun _ _ ↦ b) (fun _ _ ↦ 0)
  simpa only [PhysicalCoarseCell.regionalValue,sub_zero] using h

end FixedMass
