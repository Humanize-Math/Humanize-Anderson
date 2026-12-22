import Critical.ClockDiagonalFrame
import Critical.TransitArcLegFree
import Critical.ContactFrozen
import Critical.FastBead

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance arcSpanContactFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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


theorem span_reaction (z : ℕ → Ω) :
    reaction (c₀).b t₀ (kinetic w.2.1) z = (c₀).G z := by
  apply (((p.mode_frame h).1.solve z).1).unique
  rw [p.mode_screen h]
  exact (c₀).inverse z

theorem span_free (ha : ‖kinetic w.2.1‖ ≤ 1/8) :
    greenColumn t₀ (kinetic w.2.1) ha = (c₀).a.shortGreen (c₀).s := by
  apply ContinuousLinearMap.ext
  intro f
  apply (torusOperatorFourierBasis 1).repr.injective
  ext k
  rw [greenColumn,Mass.green,RealAxis.HeatSymbol.shortGreen,RealAxis.HeatSymbol.shortGreen,
    torusFourierMultiplier_repr,torusFourierMultiplier_repr,p.mode_symbol h]
  have ht : RealAxis.HeatSymbol.time (c₀).s = t₀ := by
    change Real.exp (- -y)^2 = _
    rw [neg_neg]
    rfl
  rw [ht]
  simp only [RealAxis.HeatSymbol.time,neg_neg,Real.exp_log (Real.sqrt_pos.mpr (Mass.pos y)),
    Real.sq_sqrt (Mass.pos y).le]
  rfl

theorem span_expansion (ha : ‖kinetic w.2.1‖ ≤ 1/8) (z : ℕ → Ω) :
    centeredColumn (c₀).b t₀ (kinetic w.2.1) ha z =
    (refSum t₀ (kinetic w.2.1) 0:ℂ) •
      ((c₀).a.shortGreen (c₀).s * (c₀).field z * (c₀).a.shortGreen (c₀).s) := by
  rw [Meter.centeredColumn,p.span_reaction h,p.span_free h ha]
  exact congrArg (fun U : UnitTorusOperator => (refSum t₀ (kinetic w.2.1) 0:ℂ) • U)
    (Contact.screened_expansion (c₀).frozen_free ((c₀).inverse z) ((c₀).screened_add z))

theorem span_grid (h : g.Room (-A,x,0)) (ha : ‖kinetic x‖ ≤ 1/8) (z : ℕ → Ω) :
    centeredColumn (g.gridPhase (g.grid.firstFace y) x) t₀ (kinetic x) ha z =
    (refSum t₀ (kinetic x) 0:ℂ) •
      (greenColumn t₀ (kinetic x) ha * (h.contact p.bound p.arc).field z *
        greenColumn t₀ (kinetic x) ha) := by
  rw [h.gridPhase_eq]
  have he : greenColumn t₀ (kinetic x) ha =
      (h.contact p.bound p.arc).a.shortGreen (h.contact p.bound p.arc).s := p.span_free h ha
  rw [he]
  exact p.span_expansion h ha z

end Shot
end Gauge
end Critical.Shield.Method.Vary
