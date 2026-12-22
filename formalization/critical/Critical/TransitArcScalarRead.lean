import Critical.TransitArcSourceValue
import Critical.TransitArcMeanRow
import Critical.TransitArcMeanContact
import Critical.TangentFlowSourceMean

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance arcScalarReadFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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




open Tangent
variable {E : Set (ℕ → Ω)} {Y U : (ℕ → Ω) → UnitTorusOperator}


open RealAxis RealAxis.HeatSymbol Stay

theorem scalar_diagonal {Z : Type} [MeasurableSpace Z] {δ : ℝ} (a : Contact Z δ)
    (z : Z) (k : Grid 4) :
    Meter.diagonal (e k) ((shortAt a k)⁻¹) (a.G z) = obs k (a.field z) := by
  let K := a.a.shortGreen a.s
  have hh : a.G z - K = K * a.field z * K :=
    Contact.screened_expansion a.frozen_free (a.inverse z) (a.screened_add z)
  have he : K (e k) = (shortAt a k:ℂ) • e k := a.a.shortGreen_mode _ _
  have hp := short_pos a k
  refine Meter.diagonal_entry (K:=K) (V:=a.field z) (fun u v => a.a.sym_short _ _ _)
    (by rw [inv_inv];exact he) (inv_ne_zero hp.ne') ((torusOperatorMode_orthonormal 1).norm_eq_one _) ?_
  have hd := congrArg (fun T : UnitTorusOperator => T (e k)) hh
  simp only [ContinuousLinearMap.sub_apply,ContinuousLinearMap.mul_apply,he,map_smul] at hd
  have hu := congrArg (fun u : UnitTorusL2 => (shortAt a k:ℂ)⁻¹ • u) hd
  rw [Meter.displacement,Complex.ofReal_inv]
  simpa only [smul_sub,inv_smul_smul₀ (Complex.ofReal_ne_zero.mpr hp.ne')] using hu

variable (h₀ : g.Room (-A,x,0))

theorem scalar_ordinary (v₁ : State) (z : ℕ → Ω) :
    (h₀.terminalChannels p v₁ 0 0).value z =
      (Meter.ordinary (g.gridPhase (g.grid.firstFace y) x) t₀ (kinetic x) 0 z:ℂ) := by
  have hr : reaction (g.gridPhase (g.grid.firstFace y) x) t₀ (kinetic x) z =
      (h₀.contact p.bound p.arc).G z := by
    rw [h₀.gridPhase_eq]
    exact p.span_reaction h₀ z
  rw [h₀.terminal_slots p zero_lt_one,← p.records_eq,h₀.ordinary_record,
    Meter.ordinary,hr]
  have hc : (shortAt (h₀.contact p.bound p.arc) 0)⁻¹ = refSum t₀ (kinetic x) 0 :=
    p.span_coefficient h₀ _
  rw [← hc,scalar_diagonal]

end Shot
end Gauge
end Critical.Shield.Method.Vary
