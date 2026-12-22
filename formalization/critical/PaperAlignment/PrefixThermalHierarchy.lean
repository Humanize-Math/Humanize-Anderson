import PaperAlignment.PrefixThermalArcs
import PaperAlignment.PrefixThermalStationary
import PaperAlignment.PrefixThermalResidual
import Critical.PairSourceFlow

/-! Resmoothing and the differential hierarchy in relative coordinates at the same fixed fraction. -/
noncomputable section
namespace Critical.Shield.Alarm.Mass.Force.Mean
open Function MeasureTheory PAM4D FixedMass ShortTest Filter Method Seed Set OffBall Modes
open scoped FixedMass ComplexConjugate InnerProductSpace Classical Topology ENNReal
local instance widthHierarchyFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
local instance widthHierarchyProb : IsProbabilityMeasure (volume : Measure UnitTorus) :=
  ⟨by rw [torusVolume4]; norm_num⟩
set_option maxHeartbeats 1600000

variable [ζ₀ : PrefixWidth]
local notation "σₕ" => ζ₀.σ

variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {V D : Ω → UnitTorusOperator} {a : RealAxis.HeatSymbol} {x y : ℝ} {n : ℕ}


omit [IsProbabilityMeasure μ] in
private theorem up_shift_σ (hs : Stationary_σ μ V x) {I : Type} [Fintype I] (i : I)
    (H : UnitTorus → ℂ) (y : UnitTorus) (z : Ends I) :
    endpointUpwardSource (physicalUpwardDaughter μ (short_time x) V i) H ((y+·) ∘ z) =
      endpointUpwardSource (physicalUpwardDaughter μ (short_time x) V i) H z := by
  refine endpointUpwardSource_stationary (physicalUpwardDaughter μ (short_time x) V i) H ?_ y z
  intro b w
  exact station_σ hs b (w ∘ upwardEndpointEquiv i)

omit [IsProbabilityMeasure μ] in
private theorem bin_shift_σ (hs : Stationary_σ μ V x) {I J : Type} [Fintype I] [Fintype J]
    (H : UnitTorus → ℂ) (y : UnitTorus)
    (z : Option (I × Bool) ⊕ Option (J × Bool) → UnitTorus) :
    endpointBinarySource (physicalBinaryDaughter (J := I) μ (short_time x) V false)
      (physicalBinaryDaughter (J := J) μ (short_time x) V true) H ((y+·) ∘ z) =
    endpointBinarySource (physicalBinaryDaughter (J := I) μ (short_time x) V false)
      (physicalBinaryDaughter (J := J) μ (short_time x) V true) H z := by
  refine endpointBinarySource_stationary
    (physicalBinaryDaughter (J := I) μ (short_time x) V false)
    (physicalBinaryDaughter (J := J) μ (short_time x) V true) H ?_ ?_ y z
  · intro b w
    exact station_σ hs b (w ∘ binaryDaughterEndpointEquiv (J := I) false)
  · intro b w
    exact station_σ hs b (w ∘ binaryDaughterEndpointEquiv (J := J) true)

theorem mixed_station_σ {I : Type} [Fintype I] (h : Inputs V D a x) (hr : Preserves V) (hd : Preserves D)
    (hs : Stationary_σ μ V x) (i : I) (y : UnitTorus) (z : Ends I) :
    physicalHeatCumulant μ (short_time x) (ordinaryGeneratorSlots V (connector a x) i) ((y+·) ∘ z) =
      physicalHeatCumulant μ (short_time x) (ordinaryGeneratorSlots V (connector a x) i) z := by
  obtain ⟨B,hB⟩ := h.field.bound
  have he := generator_split μ (short_time x) (abs_nonneg B) V (connector a x) (joiner_σ a x)
    (joiner_cont_σ _ _) (peeled_at_σ h hr hd) h.measurable
      (fun z => (hB z).trans (le_abs_self B)) i
  rw [he,he z]
  apply congrArg₂ (· + ·)
  · exact up_shift_σ hs i (joiner_σ a x) y z
  · apply Finset.sum_congr rfl
    intro S _
    exact bin_shift_σ hs (joiner_σ a x) y
      (z ∘ binaryExteriorEquiv i (Finset.mem_powerset.mp S.2))

def relativeSource_σ (μ : Measure Ω) (V D : Ω → UnitTorusOperator) (x : ℝ)
    {k l : ℕ} (e : Fin k × Bool ≃ Fin (l+1)) :=
  generator_σ μ V D x ∘ Segment.site e

theorem relativeSource_eq_σ (h : Inputs V D a x) (μ : Measure Ω) (y : ℝ)
    {l : ℕ} (e : Fin n × Bool ≃ Fin (l+1)) :
    relativeSource_σ μ V D y e = fun z =>
      ∑ i, physicalRelativeCumulant μ (short_time y) (ordinaryGeneratorSlots V (connector a x) i) e z := by
  funext z
  unfold relativeSource_σ generator_σ
  simp_rw [vary_eq h]
  rfl

theorem source_resmooth_σ (h : Inputs V D a x) (hr : Preserves V) (hd : Preserves D)
    (hs : Stationary_σ μ V x) (hxy : x < y) {l : ℕ} (e : Fin n × Bool ≃ Fin (l+1)) :
    relativeSource_σ μ V D y e = compactRelativeSmoothing4 1
      (σₕ*((Real.exp y)^2-(Real.exp x)^2)) (relativeSource_σ μ V D x e) := by
  let d := σₕ*((Real.exp y)^2-(Real.exp x)^2)
  have he : d + σₕ * radiusTime x = σₕ * radiusTime y := by unfold d radiusTime; ring
  have hp : 0 < d := by linarith only [short_mono hxy,he]
  obtain ⟨B,hB⟩ := h.field.bound
  have hu {t : ℝ} (ht : 0 < t) (ht' : t = σₕ * radiusTime y) :
      (fun z => ∑ i, physicalRelativeCumulant μ ht (ordinaryGeneratorSlots V (connector a x) i) e z) =
        relativeSource_σ μ V D y e := by subst t; exact (relativeSource_eq_σ h μ y e).symm
  rw [← hu (add_pos hp (short_time x)) he,relativeSource_eq_σ h μ x]
  exact physicalGenerator_relative_resmooth μ (short_time x) hp (abs_nonneg B) e V (connector a x)
    h.measurable (fun z => (hB z).trans (le_abs_self B)) (mixed_station_σ h hr hd hs)

theorem source_hierarchy_σ :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
      {V D : Ω → UnitTorusOperator} {a : RealAxis.HeatSymbol} {x : ℝ}
      {G : KineticMatrix} (hG : matrixCube G (1/8)), a = matrixHeat G hG →
      Real.exp x ≤ 1 → 2*Real.pi*Real.exp x ≤ 1 →
      Inputs V D a x → Preserves V → Stationary_σ μ V x →
      ∀ {n : ℕ} (e : Fin n × Bool ≃ Fin ((2*n-1)+1)),
      ENNReal.ofReal (ordinaryCumulantNorm n (Real.exp x) (relativeSource_σ μ V D x e)) ≤
        ENNReal.ofReal C * ∑ i : Fin n, ordinaryHierarchySlotSource i
          (physicalArityProfile μ (short_time x) V (Real.exp x) 8) := by
  obtain ⟨C,hC,h⟩ := joiner_cost_σ
  refine ⟨C,hC,?_⟩
  intro Ω _ μ _ V D a x G hG ha hx hπ hi hr hs n e
  subst a
  obtain ⟨B,hB⟩ := hi.field.bound
  have hd := velocity_real hi hG rfl hr
  rw [relativeSource_eq_σ hi μ x]
  exact (h hG x hx hπ).relative μ (short_time x) (abs_nonneg B) V hi.measurable
    (fun z => (hB z).trans (le_abs_self B)) (peeled_at_σ hi hr hd) e
      (station_σ hs) (mixed_station_σ hi hr hd hs)

end Critical.Shield.Alarm.Mass.Force.Mean
