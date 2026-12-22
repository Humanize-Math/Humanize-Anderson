import Critical.AnnulusActive
import Critical.AnnulusBasis

/-! Right multiplication by an arbitrary random compact operator upgrades
strong-vector measurability to measurability in operator norm. -/
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance annularResponseMeasFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 280000
set_option synthInstance.maxHeartbeats 120000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {β N K B J : ℝ} {q : Plan β} {m : Method q.setup}
  {D : Set ℝ}
local notation "State" => Trajectory.Body
local notation "Input" => ℝ × State × State
open MeanPath
variable {L R A M y : ℝ} {w u : Input} {s : Gauge W φ m B A} {j : ℕ}
open Tangent
namespace Gauge
local notation "ν₀" => (Seed.product P : Measure (ℕ → Ω))
local notation "e₀" => torusOperatorMode 1 (0:Grid 4)

open VaryMatrix
open scoped ContinuousMap


open Tangent.Cylindrical

namespace Room

variable (h : s.Room w)
local instance AnnulusResponseMeasSpace : MeasurableSpace C(UnitTorus, ℝ) := borel _
local instance AnnulusResponseMeasBorel : BorelSpace C(UnitTorus, ℝ) := ⟨rfl⟩


open Channel
open scoped ScoreNoise


variable [StandardBorelSpace Ω] [Nonempty Ω]
  {Γ I : Type} [MeasurableSpace Γ] {ρ : Measure Γ} [IsFiniteMeasure ρ]
  {b : Tangent.Motion (ℕ → Ω) Γ I (Directions (j+1))}


open Lens.Annular

omit [StandardBorelSpace Ω] [Nonempty Ω] in
private theorem measured_finite {Z : Type} [MeasurableSpace Z] {V : Z → Operator}
    (hm : ∀ x, Measurable (fun z => V z x)) (t : Finset (Grid 4)) :
    StronglyMeasurable (fun z => V z * finiteSlots t) := by
  let e : Grid 4 → UnitTorusL2 := torusOperatorMode 1
  let C (i) := (ContinuousLinearMap.smulRightL ℂ UnitTorusL2 UnitTorusL2) (innerSL ℂ (e i))
  have he : (fun z => V z * finiteSlots t) = fun z => ∑ i ∈ t, C i (V z (e i)) := by
    funext z
    ext x : 1
    change V z (finiteSlots t x) = _
    rw [finiteSlots_apply,map_sum,ContinuousLinearMap.sum_apply]
    simp only [map_smul,HilbertBasis.repr_apply_apply,torusOperatorFourierBasis_apply]
    rfl
  rw [he]
  refine Finset.stronglyMeasurable_sum _ fun i _ => ?_
  letI : TopologicalSpace.SeparableSpace UnitTorusL2 := separableSpace_unitTorusL2
  letI : SecondCountableTopology UnitTorusL2 := inferInstance
  have hv : Measurable (fun z => (V z (e i) : UnitTorusL2)) := hm _
  have hu : StronglyMeasurable (fun z => (V z (e i) : UnitTorusL2)) := hv.stronglyMeasurable
  exact (C i).continuous.comp_stronglyMeasurable hu

omit [StandardBorelSpace Ω] [Nonempty Ω] in
theorem measured_compact {Z : Type} [MeasurableSpace Z] {μ : Measure Z} {V R : Z → Operator}
    (hm : ∀ x, Measurable (fun z => V z x))
    (hr : AEStronglyMeasurable R μ) (hc : ∀ᵐ z ∂μ, IsCompactOperator (R z)) :
    AEStronglyMeasurable (fun z => V z * R z) μ := by
  refine aestronglyMeasurable_of_tendsto_ae (atTop : Filter (Finset (Grid 4)))
    (f:=fun t z => V z * finiteSlots t * R z)
    (fun t => (measured_finite hm t).aestronglyMeasurable.mul hr) ?_
  filter_upwards [hc] with z hz
  simp only [mul_assoc]
  exact tendsto_const_nhds.mul (compressed_tendsto hz)

theorem response_compact (e : Offsets W (h.channels j) b ρ A) {l : ℕ} (hl : l ≤ s.grid.k)
    {R : (ℕ → Ω) → Operator} (hr : AEStronglyMeasurable R ν₀)
    (hc : ∀ᵐ z ∂ν₀, IsCompactOperator (R z)) :
    AEStronglyMeasurable (fun z => h.jointResponse (coord (j+1)) b ρ l z * R z) ν₀ := by
  have hm : AEStronglyMeasurable (b.average ρ) ν₀ := e.measured.integral_prod_right'
  obtain ⟨V,hV,he⟩ := h.field_version (coord (j+1)) hl hm
  exact (measured_compact hV hr hc).congr
    (he.mono fun z hz => congrArg (· * R z) hz)

end Room
end Gauge
end Critical.Shield.Method.Vary

