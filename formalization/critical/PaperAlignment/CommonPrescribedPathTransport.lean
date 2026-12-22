import PaperAlignment.CommonPrescribedMeasured
import PaperAlignment.CommonPrescribedPoint
import Critical.AnnulusFlows

/-! A single family of Gaussian shifts and local rotations is used for
all terminal tests. Its correction has zero average on the full law. -/
noncomputable section
namespace Critical.Shield.Prescribed.Exposure
open Alarm
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter Set RealAxis Topology
open RealAxis.HeatSymbol Method.Vary Method.Vary.Lens ProbabilityTheory Tangent
open scoped FixedMass NNReal InnerProductSpace
local instance commonPrescribedPathTransportFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 850000

variable {Z : Type} [MeasurableSpace Z] {μ : Measure Z} [IsProbabilityMeasure μ]
  {Gₐ : KineticMatrix} {hₐ : matrixCube Gₐ (1/8)} {δ s σ : ℝ}
  (a : Exposure Z hₐ s δ)


variable {Γ I U : Type} [MeasurableSpace Γ] [NormedAddCommGroup U]
  [NormedSpace ℝ U] [CompleteSpace U] {ν : Measure Γ} [IsFiniteMeasure ν]
  {b : Motion Z Γ I U} {L : Z → U →L[ℝ] Operator} {R : ℝ}

structure Transport (a : Exposure Z hₐ s δ) (μ : Measure Z) (b : Motion Z Γ I U) (ν : Measure Γ)
    (L : Z → U →L[ℝ] Operator) (R : ℝ) where
  charts : b.Charts μ ν
  measured : AEStronglyMeasurable L μ
  bound : ∀ᵐ z ∂μ, ‖L z‖ ≤ R
  paths : ∀ᵐ t ∂ν, ∀ i, ∀ hi : i ∈ b.active t,
    Nonempty ((charts.cell t i hi).Moves a.resolved L (b.h t i.2)) ∧
      ∀ᵐ u ∂gaussianReal 0 1, Nonempty ((charts.cell t i hi).Flow a.resolved L u)

variable {a}

theorem Transport.admissible (d : a.Transport μ b ν L R) (hh : StronglyMeasurable a.resolved) (hs : 0 < σ) (f : UnitTorusL2) :
    let T z := L z (b.average ν z)
    let X := a.response σ f T
    Integrable X μ ∧ (∫ z, X z ∂μ) = 0 ∧ Integrable (fun z => X z ^ 2) μ ∧
      (∫ z, X z ^ 2 ∂μ) ≤ (Scalar.price (time s) σ f * R)^2 * ν.real univ *
        ∫ x, ‖b.raw x.2 x.1‖^2 ∂(μ).prod ν := by
  let p := a
  let D z := fderiv ℝ (Exposure.reading hₐ s σ f) (p.resolved z)
  let c := p.sensor hs f
  have hf := c.functional hh d.measured (p.read_cost hs f) d.bound
  have he : d.charts.Differentiates (p.detector σ f) (fun z => (D z).comp (L z)) := by
    filter_upwards [d.paths] with t ht
    intro i hi
    obtain ⟨⟨l⟩,hr⟩ := ht i hi
    exact ⟨l.shift c,Region.rotate_of_flow c hh (p.read_cost hs f) hr⟩
  obtain ⟨hi,hz⟩ := b.admissible (d.charts.usable hf he)
  exact ⟨hi,hz,d.charts.cost hf⟩

#print axioms Transport.admissible
end Critical.Shield.Prescribed.Exposure
