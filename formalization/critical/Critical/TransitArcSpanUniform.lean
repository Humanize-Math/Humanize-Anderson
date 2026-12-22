import Critical.TransitArcSpanContact
import Critical.TransitArcSpanSandwich
import Critical.TransitArcSpanCold

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance arcSpanUniformFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 420000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {β N K B J : ℝ} {q : Plan β} {m : Method q.setup}
  {D : Set ℝ}
local notation "State" => Trajectory.Body
open MeanPath
open Trajectory (StripChain Rules)
variable {L M R A u c y t : ℝ} {a : Course (Space Ω) m}
  {p : StripChain State (-L) (-N)} {x z : State} {i j : ℕ}
  {s : Gauge W φ m B L} {v : Gauge W φ m B M}
  {r : Rules} {rates : Contact.Rates}

open Trajectory (NearLip LocalRay direction)
open Trajectory.Chart (fieldCost sensitivity)
local notation "Input" => ℝ × State × State
variable {F : ℕ → ℝ × State × State → ℝ}
local notation "kept" => Kept W φ m B J R (-β*L) p x


namespace Gauge

open TwoLoop.Physical TwoLoop.Return
variable {tail : TailRange}


variable {g : Gauge W φ m B A} {w u' : Input}
local notation "ν₀" => (Seed.product P : Measure (ℕ → Ω))


open LinearFlow
open Trajectory.Chart (moveCost)
open Trajectory (stateBox)


namespace Shot
variable (p : g.Shot y) (h : g.Room w)


open LinearFlow.Meter
local notation "c₀" => h.contact p.bound p.arc
local notation "e" => torusOperatorMode 1
local notation "t₀" => radiusTime y



open Shield.Alarm.OffBall.Source
variable {C ξ : ℝ} {a : Coordinates.Kinetic}

theorem span_size [Nonempty Ω] (h : g.Room (-A,x,0)) (ha : ‖kinetic x‖ ≤ 1/8)
    (ht : radiusTime y ≤ 1) (hn : 0 < N) (hm : 1 ≤ A) (hc : 0 ≤ C)
    (he : SpanPrice C ξ N A)
    (hr : 0 < radiusTime y/512)
    (hh : ∀ i j, EntryPrice ν₀ hr (h.contact p.bound p.arc).field i j
      (Arc.weight (Real.exp y) i j*(C*Arc.Scale.price A 4/(Real.exp y)^6))) (i j : UnitTorus) :
    EntryPrice ν₀ hr (Meter.centeredColumn (g.gridPhase (g.grid.firstFace y) x) t₀ (kinetic x) ha)
      i j (t₀*(Real.sqrt N)⁻¹/blockScale (Real.sqrt t₀)*N^(ξ/256)) := by
  let c := h.contact p.bound p.arc
  let B₀ := q.setup.potential/g.startTime
  have hb : ∀ z, ‖c.b.V z‖ ≤ B₀ := fun z => h.bounded p.bound (restore W z)
  have hp : 0 ≤ B₀ := (norm_nonneg _).trans (hb (Classical.choice (inferInstance : Nonempty (ℕ → Ω))))
  have hb' (z) : ‖c.field z‖ ≤ B₀+B₀*(c.S/β)*B₀ :=
    (c.field z).opNorm_le_bound
      (by have := c.positive; have := q.beta; positivity) (fun f => c.field_bound hp hb f z)
  have hu : Real.sqrt t₀ = Real.exp y := Real.sqrt_sq (Real.exp_pos _).le
  rw [hu,funext (p.span_grid h ha)]
  exact span_priced (Real.exp_pos y) ht ha hc hn hm he c.field_meas hb' c.field_symmetric hh i j

end Shot
end Gauge
end Critical.Shield.Method.Vary
