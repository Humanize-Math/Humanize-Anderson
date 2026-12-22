import PaperAlignment.CommonPhiDelayedColumn
import PaperAlignment.CommonPhiPriorSmooth

noncomputable section
namespace Critical.Shield.Prescribed
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter Set Topology
open RealAxis.HeatSymbol Method.Vary Method.Vary.Lens
open Trajectory.FirstContact
open scoped FixedMass NNReal InnerProductSpace ContDiff
local instance commonPhiDelayedSourceFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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
local instance commonPhiDelayedSourceRealSpace : MeasurableSpace C(UnitTorus, ℝ) := borel _
local instance commonPhiDelayedSourceRealBorel : BorelSpace C(UnitTorus, ℝ) := ⟨rfl⟩

attribute [local instance] AnchorSite.Terminal.meas
set_option maxRecDepth 3400
variable [StandardBorelSpace Ω] [Nonempty Ω]

namespace Delayed
variable {A x₀ Cₘ J α : ℝ} {M : ℕ}

def Site (a : Gauge W φ m B n) (A x₀ Cₘ : ℝ)
    (i : Cutoff) (c : ℝ) (Gₐ M' : KineticMatrix) : Prop :=
  i.length ∈ Set.Icc n (n+1) ∧ matrixCube Gₐ (1/128) ∧
  (∀ l k, Gₐ l k = Gₐ k l) ∧ (∀ l k, M' l k = M' k l) ∧
  |c-1| < Cₘ*(coupling i.strength i.ε)^2*(i.ε⁻¹)^2 ∧
  (AnchorSite.parameters i (center i c M'),AnchorSite.coordinates Gₐ) ∈
    MovingCap.physical a A x₀

def Single (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (m : Method q.setup) (A x₀ Cₘ J : ℝ) (ha : 0 < α)
    (l : Direct.List) (r d : ℕ) (U : Finset ℕ) (B : ℝ) (n : ℕ) : Prop :=
  ∀ (a : Gauge W φ m B n) (i : Cutoff) (c : ℝ) (Gₐ M' : KineticMatrix),
    Site a A x₀ Cₘ i c Gₐ M' →
    ∀ p : AnchorSite a i (center i c M') Gₐ,
      (p.interior.phiPlane p.lower p.upper p.matrix).DelayTail (terminalFace a)
        (expense m (sourceExponent m)) J ha l r d U

/-- Only one fixed probe and one fixed tolerance are requested at a time.
The set of delays may be a singleton, or an arbitrarily separated finite
set for a joint deviation estimate. The matrix and cap vary after n. -/
def Observations (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (m : Method q.setup) (A x₀ Cₘ J : ℝ) (ha : 0 < α)
    (l : Direct.List) (hB : 0 ≤ m.width.B) (d₀ : Direct.List) : Prop :=
  ∀ r d : ℕ, ∃ U : Finset ℕ, U.Nonempty ∧ (∀ u ∈ U, d ≤ u) ∧
    ∀ᶠ b in atTop, ∀ᶠ B in atTop, ∀ᶠ n in atTop,
      Single W φ (Selection.method hB d₀ b m) A x₀ Cₘ J ha l r d U B n

private theorem finite_pair {Y : Type} {F : Filter Y} {p : ℕ → ℕ → Y → Prop}
    (h : ∀ i ≤ M, ∀ j ≤ M, ∀ᶠ y in F, p i j y) :
    ∀ᶠ y in F, ∀ i ≤ M, ∀ j ≤ M, p i j y := by
  apply (eventually_all_finite (finite_Iic M)).mpr
  intro i hi
  exact (eventually_all_finite (finite_Iic M)).mpr (h i hi)

theorem finite_stage {p : ℕ → ℕ → ℕ → ℝ → ℕ → Prop}
    (h : ∀ i j, ∀ᶠ b in atTop, ∀ᶠ B in atTop, ∀ᶠ n in atTop, p i j b B n) (M : ℕ) :
    ∀ᶠ b in atTop, ∀ᶠ B in atTop, ∀ᶠ n in atTop, ∀ i ≤ M, ∀ j ≤ M, p i j b B n := by
  filter_upwards [finite_pair (M:=M) (fun i _ j _ => h i j)] with b hb
  filter_upwards [finite_pair hb] with B hB
  exact finite_pair hB

end Delayed
end Critical.Shield.Prescribed
