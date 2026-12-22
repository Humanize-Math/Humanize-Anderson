import Critical.TransitArcSpanContact
import Critical.TransitArcMeanForm
import Critical.TransitArcMeanMove

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance arcMeanContactFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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



theorem span_coefficient (k : Grid 4) :
    (shortAt (c₀) k)⁻¹ = refSum t₀ (kinetic w.2.1) k := by
  have hh : (c₀).S = t₀ := by
    change Real.exp (- -y)^2 = _
    rw [neg_neg]
    rfl
  have hx := (room_small h).le
  have he : (refSum t₀ (kinetic w.2.1) k)⁻¹ =
      cutoffGreenSymbol t₀ (refSymbol (kinetic w.2.1) k) :=
    (eq_inv_of_mul_eq_one_left (cutoffGreenSymbol_mul_regularized (Mass.pos y)
      (refSymbol_pos hx k))).symm
  rw [← inv_inj,inv_inv,shortAt,hh,p.mode_symbol h,he]
  rfl

theorem span_observable (k : Grid 4) (T : UnitTorusOperator) :
    (observable (c₀) k k T).re =
      Meter.differential (e k) (refSum t₀ (kinetic w.2.1) k) T := by
  rw [observable_real,p.span_coefficient h]
  rfl

theorem span_action (h : g.Room (-A,x,0)) (z : ℕ → Ω) (T : UnitTorusOperator)
    (v : State) (D : UnitTorusOperator)
    (hg : Secure (g.gridPhase (g.grid.firstFace y) x) t₀ (kinetic x) M)
    (hh : ∀ f : UnitTorusL2, let ψ := hg.rawState z f
      T f = -reaction (g.gridPhase (g.grid.firstFace y) x) t₀ (kinetic x) z
        (kineticJet v ψ + D (ψ:UnitTorusL2))) :
    T = responseForm (h.contact p.bound p.arc) z v D := by
  have he : reaction (g.gridPhase (g.grid.firstFace y) x) t₀ (kinetic x) z =
      (h.contact p.bound p.arc).G z := by
    rw [h.gridPhase_eq]
    exact p.span_reaction h z
  apply ContinuousLinearMap.ext
  intro f
  have he' : hg.rawState z f = lift (h.contact p.bound p.arc) z f :=
    Subtype.ext (congrArg (fun V : UnitTorusOperator => V f) he)
  rw [hh f,he',he,responseForm_apply,lift_eq]

end Shot
end Gauge
end Critical.Shield.Method.Vary
