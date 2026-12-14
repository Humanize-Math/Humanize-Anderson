import FixedMass.ScreeningPhysicalScaleGap
import FixedMass.ScreeningMultiplication

/-! The screened spectral gap is a measurable predicate of the actual
operator section. A countable dense family in the graph of the free
operator supplies the witnesses. -/

open Function MeasureTheory PAM4D Set
open scoped FixedMass InnerProductSpace

noncomputable section
namespace FixedMass

local instance : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

private theorem measurableSet_forall_on_range {Ω X ι : Type*}
    [MeasurableSpace Ω] [TopologicalSpace X] [SecondCountableTopology X] [Nonempty ι]
    (p : ι → X) (F : Ω → X → ℝ) (hC : ∀ ω, Continuous (F ω))
    (hM : ∀ i, Measurable (fun ω ↦ F ω (p i))) :
    MeasurableSet {ω | ∀ i, F ω (p i) ≤ 0} := by
  let G := Set.range p
  letI : Nonempty G := ⟨⟨p (Classical.choice ‹Nonempty ι›),mem_range_self _⟩⟩
  let d := TopologicalSpace.denseSeq G
  have hDense : DenseRange d := TopologicalSpace.denseRange_denseSeq G
  choose u hu using fun k : ℕ ↦ (d k).2
  have hEq : {ω | ∀ i, F ω (p i) ≤ 0} = ⋂ k : ℕ, {ω | F ω (p (u k)) ≤ 0} := by
    ext ω
    simp only [mem_setOf_eq,mem_iInter]
    constructor
    · exact fun h k ↦ h (u k)
    · intro h
      let S : Set G := {v | F ω v.1 ≤ 0}
      have hClosed : IsClosed S := isClosed_le ((hC ω).comp continuous_subtype_val) continuous_const
      have hSub : Set.range d ⊆ S := by
        rintro _ ⟨k,rfl⟩
        change F ω (d k).1 ≤ 0
        rw [← hu k]
        exact h k
      have hAll : (univ : Set G) ⊆ S := by
        rw [← hDense.closure_range]
        exact closure_minimal hSub hClosed
      intro i
      exact hAll (mem_univ (⟨p i,mem_range_self i⟩ : G))
  rw [hEq]
  exact MeasurableSet.iInter fun k ↦ measurableSet_le (hM (u k)) measurable_const

set_option maxHeartbeats 850000

theorem measurableSet_physicalScreeningGapAt
    {Ω : Type*} [MeasurableSpace Ω] {m r δ : ℝ} (hm : 0 < m) (hr : 0 < r)
    (U : ScreeningPotentialSection Ω) :
    MeasurableSet {ω | physicalScreeningGapAt m hm hr δ (U.operator ω)} := by
  letI : TopologicalSpace.SeparableSpace UnitTorusL2 := separableSpace_unitTorusL2
  let A := regularizedFree m (r ^ 2) hm (pow_pos hr 2)
  let graphPoint (u : UnitTorusDomain) : UnitTorusL2 × UnitTorusL2 := (u,A u)
  let H (ω : Ω) (v : UnitTorusL2 × UnitTorusL2) :=
    (δ / r ^ 2) * ‖v.1‖ ^ 2 - (⟪v.1,v.2 - U.operator ω v.1⟫_ℂ).re
  have hContinuous (ω : Ω) : Continuous (H ω) :=
    (continuous_const.mul (continuous_fst.norm.pow 2)).sub
      (Complex.continuous_re.comp (continuous_fst.inner (continuous_snd.sub
        ((U.operator ω).continuous.comp continuous_fst))))
  have hMeas (u : UnitTorusDomain) : Measurable (fun ω ↦ H ω (graphPoint u)) := by
    change Measurable (fun ω ↦ (δ / r ^ 2) * ‖(u : UnitTorusL2)‖ ^ 2 -
      (⟪(u : UnitTorusL2), A u - U.operator ω u⟫_ℂ).re)
    have hV : Measurable (fun ω ↦ A u - U.operator ω u) :=
      (U.operator_measurable u).const_sub _
    have hInner : Continuous (fun w : UnitTorusL2 ↦ (⟪(u : UnitTorusL2),w⟫_ℂ).re) :=
      Complex.continuous_re.comp (continuous_const.inner continuous_id)
    exact (hInner.measurable.comp hV).const_sub _
  have hEq : {ω | physicalScreeningGapAt m hm hr δ (U.operator ω)} =
      {ω | ∀ u : UnitTorusDomain, H ω (graphPoint u) ≤ 0} := by
    ext ω
    change (∀ u : UnitTorusDomain, _) ↔ ∀ u : UnitTorusDomain, _
    refine forall_congr' (fun u ↦ ?_)
    change _ ≤ (⟪(u : UnitTorusL2), A u - U.operator ω u⟫_ℂ).re ↔
      _ - (⟪(u : UnitTorusL2), A u - U.operator ω u⟫_ℂ).re ≤ _
    exact sub_nonpos.symm
  rw [hEq]
  exact measurableSet_forall_on_range graphPoint H hContinuous hMeas

end FixedMass
