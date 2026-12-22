import Critical.PairSourceArity
import Critical.PairSourceWeight

/-! Stationarity is needed for each slot separately. It follows by
translation in the two internal endpoints, not by inversion of space. -/
noncomputable section
namespace Critical.Shield.Alarm.Mass.Force.Mean
open Function MeasureTheory PAM4D FixedMass ShortTest Filter Method Seed Set OffBall Modes
open scoped FixedMass ComplexConjugate InnerProductSpace Classical Topology ENNReal
local instance pairSourceFlowFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
local instance pairSourceFlowProb : IsProbabilityMeasure (volume : Measure UnitTorus) :=
  ⟨by rw [torusVolume4]; norm_num⟩
set_option maxHeartbeats 250000


variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {V D : Ω → UnitTorusOperator} {a : RealAxis.HeatSymbol} {x y : ℝ} {n : ℕ}


omit [IsProbabilityMeasure μ] in
private theorem up_shift (hs : Stationary μ V x) {I : Type} [Fintype I] (i : I)
    (H : UnitTorus → ℂ) (y : UnitTorus) (z : Ends I) :
    endpointUpwardSource (physicalUpwardDaughter μ (peeling x) V i) H ((y+·) ∘ z) =
      endpointUpwardSource (physicalUpwardDaughter μ (peeling x) V i) H z := by
  refine endpointUpwardSource_stationary (physicalUpwardDaughter μ (peeling x) V i) H ?_ y z
  intro b w
  exact station hs b (w ∘ upwardEndpointEquiv i)

omit [IsProbabilityMeasure μ] in
private theorem bin_shift (hs : Stationary μ V x) {I J : Type} [Fintype I] [Fintype J]
    (H : UnitTorus → ℂ) (y : UnitTorus)
    (z : Option (I × Bool) ⊕ Option (J × Bool) → UnitTorus) :
    endpointBinarySource (physicalBinaryDaughter (J := I) μ (peeling x) V false)
      (physicalBinaryDaughter (J := J) μ (peeling x) V true) H ((y+·) ∘ z) =
    endpointBinarySource (physicalBinaryDaughter (J := I) μ (peeling x) V false)
      (physicalBinaryDaughter (J := J) μ (peeling x) V true) H z := by
  refine endpointBinarySource_stationary
    (physicalBinaryDaughter (J := I) μ (peeling x) V false)
    (physicalBinaryDaughter (J := J) μ (peeling x) V true) H ?_ ?_ y z
  · intro b w
    exact station hs b (w ∘ binaryDaughterEndpointEquiv (J := I) false)
  · intro b w
    exact station hs b (w ∘ binaryDaughterEndpointEquiv (J := J) true)

theorem mixed_station {I : Type} [Fintype I] (h : Inputs V D a x) (hr : Preserves V) (hd : Preserves D)
    (hs : Stationary μ V x) (i : I) (y : UnitTorus) (z : Ends I) :
    physicalHeatCumulant μ (peeling x) (ordinaryGeneratorSlots V (connector a x) i) ((y+·) ∘ z) =
      physicalHeatCumulant μ (peeling x) (ordinaryGeneratorSlots V (connector a x) i) z := by
  obtain ⟨B,hB⟩ := h.field.bound
  have he := generator_split μ (peeling x) (abs_nonneg B) V (connector a x) (joiner a x)
    (joiner_cont _ _) (peeled_at h hr hd) h.measurable
      (fun z => (hB z).trans (le_abs_self B)) i
  rw [he,he z]
  apply congrArg₂ (· + ·)
  · exact up_shift hs i (joiner a x) y z
  · apply Finset.sum_congr rfl
    intro S _
    exact bin_shift hs (joiner a x) y
      (z ∘ binaryExteriorEquiv i (Finset.mem_powerset.mp S.2))

theorem vary_eq (h : Inputs V D a x) (i : Fin n) :
    vary V D i = ordinaryGeneratorSlots V (connector a x) i := by
  funext j
  letI : DecidableEq (Fin n) := fun i j => Classical.propDecidable (i = j)
  unfold ordinaryGeneratorSlots
  by_cases hj : j = i
  · subst j
    rw [vary,if_pos rfl,update_self]
    exact funext h.split
  rw [vary,if_neg hj,update_of_ne hj]

def relativeSource (μ : Measure Ω) (V D : Ω → UnitTorusOperator) (x : ℝ)
    {k l : ℕ} (e : Fin k × Bool ≃ Fin (l+1)) :=
  generator μ V D x ∘ Segment.site e

theorem relativeSource_eq (h : Inputs V D a x) (μ : Measure Ω) (y : ℝ)
    {l : ℕ} (e : Fin n × Bool ≃ Fin (l+1)) :
    relativeSource μ V D y e = fun z =>
      ∑ i, physicalRelativeCumulant μ (peeling y) (ordinaryGeneratorSlots V (connector a x) i) e z := by
  funext z
  unfold relativeSource generator
  simp_rw [vary_eq h]
  rfl

theorem source_resmooth (h : Inputs V D a x) (hr : Preserves V) (hd : Preserves D)
    (hs : Stationary μ V x) (hxy : x < y) {l : ℕ} (e : Fin n × Bool ≃ Fin (l+1)) :
    relativeSource μ V D y e = compactRelativeSmoothing4 1
      (1/16*((Real.exp y)^2-(Real.exp x)^2)) (relativeSource μ V D x e) := by
  let d := 1/16*((Real.exp y)^2-(Real.exp x)^2)
  have he : d + radiusTime x/16 = radiusTime y/16 := by unfold d radiusTime; ring
  have hp : 0 < d := by linarith only [peeled_mono hxy,he]
  obtain ⟨B,hB⟩ := h.field.bound
  have hu {t : ℝ} (ht : 0 < t) (ht' : t = radiusTime y/16) :
      (fun z => ∑ i, physicalRelativeCumulant μ ht (ordinaryGeneratorSlots V (connector a x) i) e z) =
        relativeSource μ V D y e := by subst t; exact (relativeSource_eq h μ y e).symm
  rw [← hu (add_pos hp (peeling x)) he,relativeSource_eq h μ x]
  exact physicalGenerator_relative_resmooth μ (peeling x) hp (abs_nonneg B) e V (connector a x)
    h.measurable (fun z => (hB z).trans (le_abs_self B)) (mixed_station h hr hd hs)

theorem source_hierarchy :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
      {V D : Ω → UnitTorusOperator} {a : RealAxis.HeatSymbol} {x : ℝ}
      {G : KineticMatrix} (hG : matrixCube G (1/8)), a = matrixHeat G hG →
      Real.exp x ≤ 1 → 2*Real.pi*Real.exp x ≤ 1 →
      Inputs V D a x → Preserves V → Stationary μ V x →
      ∀ {n : ℕ} (e : Fin n × Bool ≃ Fin ((2*n-1)+1)),
      ENNReal.ofReal (ordinaryCumulantNorm n (Real.exp x) (relativeSource μ V D x e)) ≤
        ENNReal.ofReal C * ∑ i : Fin n, ordinaryHierarchySlotSource i
          (physicalArityProfile μ (peeling x) V (Real.exp x) 8) := by
  obtain ⟨C,hC,h⟩ := joiner_cost
  refine ⟨C,hC,?_⟩
  intro Ω _ μ _ V D a x G hG ha hx hπ hi hr hs n e
  subst a
  obtain ⟨B,hB⟩ := hi.field.bound
  have hd := velocity_real hi hG rfl hr
  rw [relativeSource_eq hi μ x]
  exact (h hG x hx hπ).relative μ (peeling x) (abs_nonneg B) V hi.measurable
    (fun z => (hB z).trans (le_abs_self B)) (peeled_at hi hr hd) e
      (station hs) (mixed_station hi hr hd hs)

end Critical.Shield.Alarm.Mass.Force.Mean
