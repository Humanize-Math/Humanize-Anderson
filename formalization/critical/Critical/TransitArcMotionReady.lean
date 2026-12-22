import Critical.TransitArcMotionWindow
import Critical.TransitArcSpanSamples
import Critical.TransitArcLegTiltMotion

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance arcMotionReadyFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 520000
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
local instance arcMotionReadySpace : MeasurableSpace C(UnitTorus, ℝ) := borel _
local instance arcMotionReadyBorel : BorelSpace C(UnitTorus, ℝ) := ⟨rfl⟩

open Channel
open scoped ScoreNoise

open Tangent.Cylindrical.Local


open LinearFlow.Meter Shield.Alarm.OffBall
attribute [local instance] dual


variable [StandardBorelSpace Ω] [Nonempty Ω]
  {Γ I : Type} [MeasurableSpace Γ] {x : State}
  {α β₀ : ℝ} {a L₀ a₀ : Coordinates.Kinetic} {t ξ σ κ C D₀ : ℝ} {Y : (ℕ → Ω) → Operator}
  {p : Seed.Cover (Real.sqrt t)} {hr : 0 < t/512}


open LinearFlow.Meter.Trace.Growth
local notation "τ" => RealAxis.HeatSymbol.time


open Coordinates


def MotionReady (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (m : Method q.setup) (B ξ C α N : ℝ) :=
  ∀ {A}, N ≤ A → ∀ {s : Gauge W φ m B A} {x : State}, s.Room (-A,x,0) →
    ∀ {y : ℝ}, s.Shot y → -A ≤ y → y < -β*A →
    ∀ hr : 0 < τ (-y)/512,
      SourceWindow s ∧ 2*Real.pi*Real.sqrt (τ (-y)) ≤ 1 ∧
      ∃ L H c, 0 ≤ H ∧ MotionWindow (β/2) heatCost L H c C α ξ N ∧
        MotionStable W hr (reaction (s.gridPhase (s.grid.firstFace y) x) (τ (-y)) (kinetic x))
          (Real.sqrt (τ (-y))) L H c

omit [Nonempty Ω] in
theorem motion_ready (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (m : Method q.setup) (hm : m.Profiles) (B : ℝ)
    (hx : 0 < ξ) (hu : ξ ≤ 1) :
    ∃ α₀ > (0:ℝ), ∀ α, 0 < α → α ≤ α₀ → ∀ C, 2 ≤ C →
      ∀ᶠ N in atTop, MotionReady W φ m B ξ C α N := by
  obtain ⟨L,H,c,_,hH,hc,he⟩ := span_samples W φ m hm B
  obtain ⟨A₀,h₀⟩ := eventually_atTop.mp
    (he.and ((source_windows W φ m B).and (small_sections q.setup.beta)))
  obtain ⟨α₀,hα₀,hwin⟩ := motion_windows (half_pos q.beta)
    (show 0 ≤ heatCost by unfold heatCost; positivity) hx hu hc L H
  refine ⟨α₀,hα₀,?_⟩
  intro α hα hα' C hC
  filter_upwards [hwin α hα hα' C hC,eventually_ge_atTop A₀] with N hf hn A ha s x h y p hl hy
  obtain ⟨hg,hs,hπ⟩ := h₀ A (hn.trans ha)
  have heq : τ (-y) = radiusTime y := by rw [RealAxis.HeatSymbol.time,neg_neg]; rfl
  have hb : 2*Real.pi*Real.sqrt (τ (-y)) ≤ 1 := (hπ _ (s.grid.onArc p.bound p.arc).short).2
  rw [heq] at hb ⊢
  intro hr
  refine ⟨hs s,hb,L,H,c,hH,hf,?_⟩
  intro i R hR
  filter_upwards [hg h p hl hy hr i hR] with v hv j hj z
  rw [Real.sq_sqrt (Mass.pos y).le]
  exact hv j hj z

end Room
end Gauge
end Critical.Shield.Method.Vary
