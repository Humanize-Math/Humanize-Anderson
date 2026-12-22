import PaperAlignment.CommonPhiRefReady

noncomputable section
namespace Critical.Shield.Prescribed
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter Set Topology
open RealAxis.HeatSymbol Method.Vary Method.Vary.Lens
open Trajectory.FirstContact
open scoped FixedMass NNReal InnerProductSpace
local instance commonPhiRefPaperFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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

open Lifts (MatrixData)
local notation "Args" => (ℝ × State) × MatrixData

/-- Joint variation in all five blocks of the paper, without keeping the
reference matrix fixed in the neighborhoods. The last two coordinates are
the ten centered entries of G and the ten centered entries of Gₐ. -/
theorem phi_moving_strip (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (m : Method q.setup) (B : ℝ) :
    ∀ᶠ n : ℕ in atTop, ∀ (a : Gauge W φ m B n),
    (∀ (j : ℕ) (hj : j ≤ a.grid.k),
      Continuous (fun z : MovingCap.Charts a × (a.grid.arc j) =>
        MovingCap.amplitude hj z.1 z.2)) ∧
    ∀ A > 0, ∀ x₀ > 0, ∀ K : Set Args, IsCompact K → K ⊆ MovingCap.admissible a →
      IsCompact (K ∩ MovingCap.physical a A x₀) ∧ IsOpen (MovingCap.expanded a A x₀) ∧
      ∃ η > 0, Metric.cthickening η (K ∩ MovingCap.physical a A x₀) ⊆ MovingCap.expanded a A x₀ := by
  filter_upwards [tendsto_natCast_atTop_atTop.eventually (Gauge.account W φ m B)] with n hn
  intro a
  exact ⟨fun _ hj => MovingCap.amplitude_joint (hn a) hj,
    fun _ hA _ hx _ hK hi => MovingCap.compact_tube (hn a) hA hx hK hi⟩

#print axioms phi_moving_strip
end Critical.Shield.Prescribed
