import Critical.MeterSites

/-! Adding fixed-reference mean sensors to the rule at each integer.
The other sensors and the velocity budget are left unchanged. -/
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 520000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {β N K B J : ℝ} {q : Plan β} {m : Method q.setup}
  {D : Set ℝ}
local notation "State" => Trajectory.Body
local notation "Input" => ℝ × State × State
open MeanPath
variable {L R A M y : ℝ} {w u : Input} {s : Gauge W φ m B A} {j : ℕ}

open Trajectory (Rules stateBox compact_stateBox activeStrip velocities LocalRay direction)
open Trajectory.Chart (moveCost)
variable {r : Rules}

def observe (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (m : Method q.setup) (B J R : ℝ) (r : Rules) : Rules :=
  { r with
    domain := fun _ n => stateBox n
    tests := fun N n => Views W φ m B J R N (cost r N) n (r.tests N n) }

theorem observe_means (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (m : Method q.setup) (B J R : ℝ) (r : Rules) :
    ∀ᶠ N in atTop, ObservesMean W φ m B J R N (observe W φ m B J R r) :=
  ObservesMean.of_structure (.of_forall fun _ _ => Set.Subset.rfl)
    (.of_forall fun N n => ⟨r.tests N n,rfl⟩)

theorem observe_local : (observe W φ m B J R r).Local N ↔
    ∀ n : ℕ, activeStrip N n → ∀ w ∈ stateBox n,
      ∃ d ∈ velocities kinetic (moveCost r.K N r.δ), ∀ᶠ u in 𝓝[stateBox n] w,
        d ∈ (r.tests N n).good u ∧
        ∀ {L A : ℝ} (g : Gauge W φ m B A), ⌊A⌋₊ = n → N ≤ A → A ≤ -u.1 →
          Site W φ m B J R N L n u → LocalRay (g.view (-β*L)) u (direction d) (cost r N) := by
  constructor
  · intro h n hn w hw
    obtain ⟨d,hd,hg⟩ := (h n hn).2 w hw
    exact ⟨d,hd,hg.mono fun _ h' => views_good.mp h'⟩
  intro h n hn
  refine ⟨compact_stateBox n,?_⟩
  intro w hw
  obtain ⟨d,hd,hg⟩ := h n hn w hw
  exact ⟨d,hd,hg.mono fun _ h' => views_good.mpr h'⟩

end Critical.Shield.Method.Vary
