import PaperAlignment.CommonPhiPriorCap
import PaperAlignment.CommonPhiPathSchedule

noncomputable section
namespace Critical.Shield.Prescribed
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter Set Topology
open RealAxis.HeatSymbol Method.Vary Method.Vary.Lens
open Trajectory.FirstContact
open scoped FixedMass NNReal InnerProductSpace ContDiff
local instance commonPhiPathDataFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 850000
local notation "State" => Trajectory.Body
open Trajectory.Body

variable {β : ℝ} {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier} {q : Seed.Plan β} {m : Method q.setup}
  {B n L s σ : ℝ} {Gₐ : KineticMatrix}
  {a : Gauge W φ m B n} {x v : State}

local notation "μ" => Method.supply P
local notation "Q₀" => normalProduct (Seed.product P)

open Tangent.Match Lifts
open Alarm Method
open scoped ScoreNoise ContinuousMap ENNReal
open Tangent.Cylindrical
set_option synthInstance.maxHeartbeats 150000
local instance commonPhiPathDataRealSpace : MeasurableSpace C(UnitTorus, ℝ) := borel _
local instance commonPhiPathDataRealBorel : BorelSpace C(UnitTorus, ℝ) := ⟨rfl⟩

variable [StandardBorelSpace Ω] [Nonempty Ω]



open Tangent Tangent.Cylindrical.Channel
variable {i : Cutoff} {θ ρ : ℝ} (p : AnchorSite a i x Gₐ)
local notation "Bloc" => Tangent.Match.Velocity MatrixData
local notation "endIndex" => Tangent.Radii.count n n θ
local notation "rad" => Tangent.Radii.radius n n θ
local notation "P₀" => (Seed.product P : Measure (ℕ → Ω))

/-- Actual annular rotations and the measured L^128 kernel norms.
There is no independent array of bounds on those norms. -/
def PathEstimates (a : Gauge W φ m B n) (hβ : β ≤ 1/100)
    (θ C J : ℝ) (b : ℕ) {α : ℝ} (ha : 0 < α) (l : Direct.List) (Z : ℕ → ℕ → ℝ)
    (i : Cutoff) (c : ℝ) (Gₐ M' : KineticMatrix) : Prop :=
  ∀ (p : AnchorSite a i (center i c M') Gₐ) (fit : Tangent.Radii.Fit n n θ)
    (hy : a.Account (Real.exp (2*n))),
  (p.interior.phiPlane p.lower p.upper p.matrix).PhysicalUpper (terminalFace a)
      (expense m (sourceExponent m)) J b ha l Z ∧
  ∃ (ρ : ℝ) (hρ : 0 < ρ) (hr : ρ < 1/32) (R : p.Rotations θ),
    AnchorSite.FiniteSchedule fit hβ hρ hr R ∧
    let t := p.physicalTable fit hβ hy
      (AnchorSite.measuredD fit hβ hρ hr R) (AnchorSite.measuredD_nonneg fit hβ hρ hr R)
    t.Expansions φ Gₐ C i.length c (coupling i.strength i.ε)

theorem path_to_physical {C J α c : ℝ} {M' : KineticMatrix}
    {hβ : β ≤ 1/100} {b : ℕ} {ha : 0 < α} {l : Direct.List} {Z : ℕ → ℕ → ℝ} {i : Cutoff}
    (h : PathEstimates a hβ θ C J b ha l Z i c Gₐ M') :
    PhysicalEstimates a hβ θ C J b ha l Z i c Gₐ M' := by
  intro p fit hy
  obtain ⟨hf,ρ,hρ,hr,R,hf',hex⟩ := h p fit hy
  refine ⟨AnchorSite.measuredD fit hβ hρ hr R,AnchorSite.measuredD_nonneg fit hβ hρ hr R,
    ρ,hρ,hr,hex,hf,?_⟩
  intro X _ hX
  exact AnchorSite.schedule_trial fit hβ hρ hr R hf' X hX.speed

end Critical.Shield.Prescribed
