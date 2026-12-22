import Critical.TransitArcLowPass
import Critical.ClockDiagonalSecant

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance arcStateFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 70000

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

open LinearFlow
namespace Shot
variable (p : s.Shot y)
variable {v : Input} {ε E : ℝ}

variable (h : s.Room w)
local notation "c₀" => h.contact p.bound p.arc
local notation "e" => torusOperatorMode 1
local notation "t₀" => RealAxis.HeatSymbol.time (-y)
local notation "α₀" => Meter.refSum t₀ 0

def harmonicState (k : Grid 4) (z : ℕ → Ω) : UnitTorusDomain :=
  ⟨(c₀).fixedG z (e k),((c₀).fixed_spec h.near q.short z).1.inDomain _⟩

theorem harmonic_symmetric (z : ℕ → Ω) : Meter.Symmetric ((c₀).fixedG z) :=
  Screen.iso.sym_screen (-y) (c₀).b (c₀).fixedG
    (fun r => ((c₀).fixed_spec h.near q.short r).1) z

private theorem adjust_sum {U : Type} [AddCommGroup U] (x y z : U) :
    x + z + (y - x) = y + z := by abel

theorem harmonic_step (k : Grid 4) (z : ℕ → Ω) {t : ℝ} (g : s.Room (w+t • v)) (ht : t ≠ 0) :
    let f := p.harmonicState h k z
    (g.contact p.bound p.arc).fixedG z
      (e k + (t:ℂ) • fieldStep (g:=s) (s.grid.firstFace y) w v t z f) = (f:UnitTorusL2) := by
  intro f
  let d := g.contact p.bound p.arc
  have he : (c₀).fixedOp z f = e k := ((c₀).fixed_spec h.near q.short z).1.apply_inverse _
  have hi : e k + (t:ℂ) • fieldStep (g:=s) (s.grid.firstFace y) w v t z f =
      d.fixedOp z f := by
    rw [p.field_expand h z g ht,← he,Contact.fixedOp,Contact.fixedOp,
      RealAxis.HeatSymbol.screened_apply,RealAxis.HeatSymbol.screened_apply]
    exact adjust_sum ((c₀).b.A z f) (d.b.A z f) (Screen.iso.L (-y) (f:UnitTorusL2))
  exact (congrArg (d.fixedG z) hi).trans ((d.fixed_spec g.near q.short z).1.inverse_apply f)

def harmonicResponse (v : Input) (D : (ℕ → Ω) → Operator) (k : Grid 4) (z : ℕ → Ω) :=
  let f := p.harmonicState h k z
  (-(α₀ k)^2)*(⟪kineticJet v.2.1 f + D z (f:UnitTorusL2),(f:UnitTorusL2)⟫_ℂ).re

def harmonicJet (v : Input) (k : Grid 4) :=
  p.harmonicResponse h v (h.jet v s.surface (s.grid.firstFace y)) k

end Shot
end Gauge
end Critical.Shield.Method.Vary
