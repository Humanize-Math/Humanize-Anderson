import PaperAlignment.CommonPrescribedMeasured
import PaperAlignment.CommonPrescribedPoint
import Critical.AnnulusFlows

/-! A single family of Gaussian shifts and local rotations is used for
all terminal tests. Its correction has zero average on the full law. -/
noncomputable section
namespace Critical.Shield.Prescribed.Face
open Alarm
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter Set RealAxis Topology
open RealAxis.HeatSymbol Method.Vary Method.Vary.Lens ProbabilityTheory Tangent
open scoped FixedMass NNReal InnerProductSpace
local instance commonPrescribedMotionLawFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 850000

variable {β : ℝ} {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier} {q : Seed.Plan β} {m : Method q.setup}
  {Gₐ : KineticMatrix} (hₐ : matrixCube Gₐ (1/128)) {B s σ : ℝ}
  (a : Face W φ m (Gₐ := Gₐ) B s)
local notation "μ" => Method.supply P
local notation "gₐ" => enlarge hₐ (show (1:ℝ)/128 ≤ 1/8 by norm_num)

variable {Γ I U : Type} [MeasurableSpace Γ] [NormedAddCommGroup U]
  [NormedSpace ℝ U] [CompleteSpace U] {ν : Measure Γ} [IsFiniteMeasure ν]
  {b : Motion (Space Ω) Γ I U} {L : Space Ω → U →L[ℝ] Operator} {R : ℝ}

structure Transport (b : Motion (Space Ω) Γ I U) (ν : Measure Γ)
    (L : Space Ω → U →L[ℝ] Operator) (R : ℝ) where
  charts : b.Charts μ ν
  measured : AEStronglyMeasurable L μ
  bound : ∀ᵐ z ∂μ, ‖L z‖ ≤ R
  paths : ∀ᵐ t ∂ν, ∀ i, ∀ hi : i ∈ b.active t,
    Nonempty ((charts.cell t i hi).Moves (a.view hₐ).resolved L (b.h t i.2)) ∧
      ∀ᵐ u ∂gaussianReal 0 1, Nonempty ((charts.cell t i hi).Flow (a.view hₐ).resolved L u)

variable {a hₐ}

theorem Transport.admissible (d : a.Transport hₐ b ν L R) (hs : 0 < σ) (f : UnitTorusL2) :
    let T z := L z (b.average ν z)
    let X := (a.view hₐ).response σ f T
    Integrable X μ ∧ (∫ z, X z ∂μ) = 0 ∧ Integrable (fun z => X z ^ 2) μ ∧
      (∫ z, X z ^ 2 ∂μ) ≤ (Scalar.price (time s) σ f * R)^2 * ν.real univ *
        ∫ x, ‖b.raw x.2 x.1‖^2 ∂(μ).prod ν := by
  let p := a.view hₐ
  let D z := fderiv ℝ (Exposure.reading gₐ s σ f) (p.resolved z)
  let c := p.sensor hs f
  have hh := a.strong_view hₐ
  have hf := c.functional hh d.measured (p.read_cost hs f) d.bound
  have he : d.charts.Differentiates (p.detector σ f) (fun z => (D z).comp (L z)) := by
    filter_upwards [d.paths] with t ht
    intro i hi
    obtain ⟨⟨l⟩,hr⟩ := ht i hi
    exact ⟨l.shift c,Region.rotate_of_flow c hh (p.read_cost hs f) hr⟩
  obtain ⟨hi,hz⟩ := b.admissible (d.charts.usable hf he)
  exact ⟨hi,hz,d.charts.cost hf⟩

#print axioms Transport.admissible
end Critical.Shield.Prescribed.Face
