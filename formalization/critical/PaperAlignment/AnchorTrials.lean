import PaperAlignment.AnchorMeasured
import PaperAlignment.PowerLensCrudeExact

/-! The estimates are uniform along the actual trial family.
In the last inequality the non-free part is retained as a physical integral. -/
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance anchTrialsFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 740000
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


open Channel
open Tangent.Cylindrical.Local
open Tangent.Cylindrical.Local.Lattice
open scoped ScoreNoise
open Tangent.Radii
open Lifts (MatrixData)

variable {θ C : ℝ}


open Trajectory (direction)
namespace Board
variable [StandardBorelSpace Ω] [Nonempty Ω]
variable (d : Board s w N θ M)
local notation "endIndex" => Tangent.Radii.count N A θ
local notation "r₀" => Tangent.Radii.radius N A θ 0
local notation "h₀" => d.room.self_of_nhds
local notation "TangentV" => Tangent.Match.Velocity MatrixData


open Tangent.Match


local notation "rad" => Tangent.Radii.radius N A θ
open TwoLoop.Return.Difference
local notation "table₀" => s.table d.fit d.small d.room
local notation "load₀" => d.physicalReadings
variable {g H : ℝ} {X : TangentV}



open scoped ENNReal
open Tangent.Anchored Shot
local notation "Op" => UnitTorusOperator
variable {k : ℕ}
set_option Elab.async false

variable [HeatRatio]

def anchoredTrial (D : ℝ) (X : TangentV) : Prop :=
  (∀ {i} (hi : i ≤ endIndex), d.beamPeak hi X ≠ ⊤ ∧
    d.anchorCov hi hi X = d.sourceCovariance hi X ∧
    ∀ {l} (hl : l ≤ endIndex), d.regularAt hi hl X) ∧
  ∀ {i} (hi : i < endIndex),
    d.anchorMass hi.le hi.le X = d.anchorMass hi.le hi X ∧
    d.anchorKinetic hi.le hi.le X = d.anchorKinetic hi.le hi X ∧
    d.anchorCov hi.le hi.le X = d.anchorCov hi.le hi X ∧
    d.anchoredU hi.le hi.le X = d.anchoredU hi.le hi X ∧
    d.anchoredF hi.le hi.le X = d.anchoredF hi.le hi X ∧
    d.signedTransfer D hi X

theorem T_anchored_trials (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ {β : ℝ} {q : Plan β} (m : Method q.setup) (B : ℝ),
      103 < m.H → ∀ᶠ N in atTop, ∀ {A θ M C J : ℝ}
      {s : Gauge W φ m B A} {w : Input} (d : Board s w N θ M),
      Regime C N θ → w ∈ Plate β J A →
      0 < w.2.1.2.1 → w.2.1.2.1^2 * N ≤ 64 →
      ∀ {a b : ℝ}, |a| ≤ A → |b| ≤ A → ∀ x : TangentV,
        d.anchoredTrial D (Tangent.Match.trial a b w.2.1.2.1 x) := by
  obtain ⟨D,hD,hfree⟩ := free_third heatRatio_pos
  refine ⟨D,hD,fun {β q} m B hh => ?_⟩
  have ht : (0:ℝ) < 1/100 := by norm_num
  filter_upwards [crude_exact_rows ht le_rfl W φ m B hh,row_budget W φ m B] with N hf hb
  intro A θ M C J s w d hr hp hg hq a b ha hb' x
  let X := Tangent.Match.trial a b w.2.1.2.1 x
  have h : d.ShortPointOrders ht X 128 (Real.exp ((historyExponent m+62)*A) * trialInput w.2.1.2.1 (⌊A⌋₊:ℝ) x) := (hf d hr hp hg hq ha hb' x).1
  have hbudget := (hb d hp).1
  have hfin {i} (hi : i ≤ Tangent.Radii.count N A θ) : d.beamPeak hi X ≠ ⊤ :=
    d.beam_finite ht h hi
  refine ⟨fun {_} hi => ⟨hfin hi,d.anchor_covariance hi X,fun {_} hl => d.measured_at ht h hi hl⟩,?_⟩
  intro i hi
  obtain ⟨hm,hz,hb₀,hu,hf₀⟩ := d.anchored_motion hi X hbudget (hfin hi.le)
  exact ⟨hm,hz,hb₀,hu,hf₀,d.transfer_anchored hi hr hbudget (hfin hi.le)
    (d.measured_at ht h _ _) (d.measured_at ht h _ _) hfree⟩

end Board
end Gauge
end Critical.Shield.Method.Vary
end
