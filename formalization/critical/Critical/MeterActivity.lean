import Critical.MeterMeasured

/-! A rule for actual physical velocity tests. The measurements are
signed first moments of the explicit potential jet. -/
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
open Tangent

open Trajectory (Rules stateBox activeStrip velocities direction)
open Trajectory.Chart (moveCost)
variable {r : Rules}

def Measures (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (m : Method q.setup) (B J R N : ℝ) (r : Rules) : Prop :=
  ∀ n : ℕ, activeStrip N n → ∀ w ∈ stateBox n,
    ∃ d ∈ velocities kinetic (moveCost r.K N r.δ), ∀ᶠ u in 𝓝[stateBox n] w,
      d ∈ (r.tests N n).good u ∧
      ∀ {L A : ℝ} (g : Gauge W φ m B A), ⌊A⌋₊ = n → N ≤ A → A ≤ -u.1 →
        Site W φ m B J R N L n u → ∀ p : g.Shot (-β*L), p.Measured u (direction d) (cost r N)

theorem observe_measured (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (m : Method q.setup) (B J R : ℝ) :
    ∀ᶠ N in atTop, ∀ r : Rules, Measures W φ m B J R N r →
      (observe W φ m B J R r).Local N ∧ ObservesMean W φ m B J R N (observe W φ m B J R r) := by
  obtain ⟨T,ht⟩ := eventually_atTop.mp (Gauge.account W φ m B)
  filter_upwards [Gauge.rooms W φ m B J R,observe_balanced W φ m B J R,eventually_ge_atTop T]
    with N hn hb hT
  intro r h
  apply hb r
  intro n h₁ w h₂
  obtain ⟨d,hd,h₃⟩ := h n h₁ w h₂
  refine ⟨d,hd,?_⟩
  filter_upwards [h₃] with u hu
  refine ⟨hu.1,?_⟩
  intro L A g he ha hw hs p
  exact (hu.2 g he ha hw hs p).balanced (ht A (hT.trans ha) g) (hn g he ha u hw hs)

end Critical.Shield.Method.Vary
