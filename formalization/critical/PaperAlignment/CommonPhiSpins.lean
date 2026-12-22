import PaperAlignment.CommonPhiWindow
import Critical.AnnulusSource

noncomputable section
namespace Critical.Shield.Prescribed
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter Set Topology
open RealAxis.HeatSymbol Method.Vary Method.Vary.Lens
open Trajectory.FirstContact
open scoped FixedMass NNReal InnerProductSpace
local instance commonPhiSpinsFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 850000
local notation "State" => Trajectory.Body
open Trajectory.Body

variable {β : ℝ} {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier} {q : Seed.Plan β} {m : Method q.setup}
  {B n L s σ : ℝ} {Gₐ : KineticMatrix}
  {a : Gauge W φ m B n} {x v : State}

local notation "Input" => ℝ × State × State
open Method
local notation "P₀" => (Seed.product P : Measure (ℕ → Ω))
local notation "Q₀" => (Method.supply P)

open Tangent Tangent.Cylindrical Lens.Annular
namespace Exposure
variable {Z : Type} [MeasurableSpace Z] {δ : ℝ} {hₐ : matrixCube Gₐ (1/8)}
  (p : Exposure Z hₐ s δ)

def screenedElliptic : Elliptic p.bare.V p.resolved (time s / δ) where
  a := Lens.principal p.bare.ref
  L := (matrixHeat Gₐ hₐ).L s
  unit z := (p.graph_rule z).1
  val z := (p.graph_rule z).2.symm
  symm := (matrixHeat Gₐ hₐ).sym_screen s p.bare p.resolved p.inverse
  upper := p.bound

variable {Γ I U : Type} [MeasurableSpace Γ] [NormedAddCommGroup U]
  [NormedSpace ℝ U] [TopologicalSpace.SeparableSpace U] [SecondCountableTopology (U →L[ℝ] ℝ)]
  {ν : Measure Γ} [IsFiniteMeasure ν] {μ : Measure Z} [IsProbabilityMeasure μ]
  {b : Motion Z Γ I U}
  {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E]
  [BorelSpace E] [SecondCountableTopology E]
  {X : Z → E} {D : U →L[ℝ] E} {V : E → Operator} {C : ℝ≥0}

def spinTransport (g : Inputs μ X p.bare.V D V C) (c : b.Charts μ ν)
    (ht : ∀ᵐ t ∂ν, ∀ i, ∀ hi : i ∈ b.active t,
      Nonempty (Spin (c.cell t i hi) X D (b.h t i.2)))
    (hr : StronglyMeasurable p.resolved) :
    p.Transport μ b ν (Region.compressed p.resolved g.rate)
      ((time s / δ)^2 * (C * ‖D‖)) where
  charts := c
  measured := (noise_measured (L:=g.rate) g.measured_rate hr p.screenedElliptic.compact).aestronglyMeasurable
  bound := by
    refine .of_forall fun z => ?_
    exact ((Gauge.Shot.MotionData.sandwich (p.resolved z)).opNorm_comp_le (g.rate z)).trans
      (mul_le_mul ((Gauge.Shot.MotionData.sandwich_bound _).trans
        (pow_le_pow_left₀ (norm_nonneg _) (p.bound z) 2)) (g.rate_bound z)
        (norm_nonneg _) (sq_nonneg _))
  paths := by
    filter_upwards [ht] with t ht'
    intro i hi
    obtain ⟨k⟩ := ht' i hi
    exact ⟨⟨k.slide g p.screenedElliptic⟩,k.cycle g p.screenedElliptic hr⟩

#print axioms spinTransport
end Exposure
end Critical.Shield.Prescribed
