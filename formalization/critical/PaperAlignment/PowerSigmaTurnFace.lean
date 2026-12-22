import PaperAlignment.PowerSigmaTurnHead
import Critical.SpatialRestartOrbitTerminalTail

noncomputable section
namespace Critical.Shield.Method.Vary
variable [HeatRatio]
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance arcSpanTurnFaceInstRatio : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 300000
set_option pp.deepTerms false
set_option Elab.async false

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {β N K B J : ℝ} {q : Plan β} {m : Method q.setup}
  {D : Set ℝ}
local notation "State" => Trajectory.Body
local notation "Input" => ℝ × State × State
open MeanPath
variable {L R A M y : ℝ} {w u : Input} {s : Gauge W φ m B A} {j : ℕ}

open Trajectory (activeStrip stateBox Rules direction velocities)
variable {n : ℕ} {C : ℝ} {r : Rules}

open Tangent Tangent.Match Tangent.Radii
open Lifts (MatrixData)
open Trajectory.Chart (moveCost)
variable {θ g a b d : ℝ} {T : Readings MatrixData}

open Tangent.Origin TwoLoop.Physical

namespace Gauge


namespace Room
local notation "ν₀" => (Seed.product P : Measure (ℕ → Ω))
local notation "I" => Grid 4
variable (h : s.Room w)
open Outer.Modulation
local notation "Op" => UnitTorusOperator
local notation "H" => UnitTorusL2

local notation "ν₁" => Seed.product P

open RealAxis.HeatSymbol Outer Outer.Residual
open Alarm.OffBall.Collar

open Alarm.OffBall

open Alarm.OffBall.Source
open Tangent.Even
variable {rates : Contact.Rates} {e : TailRange}


open Scan
open private turn_before from Critical.SpatialRestartOrbitTerminalTail
open private tube_ratio turn_begin from PaperAlignment.PowerSigmaTurnHead

theorem turn_ratio_face (w : Input) (h : s.Room w)
    {j : ℕ} (hj : j < s.grid.k) (hy : y ∈ s.grid.arc j)
    (hx : Trajectory.Body.Safe β J A w.2.1) (hv : Through (s.sample w.2.1) P (-β*A) R)
    (hr : 5*R < rates.height φ β J)
    (ht : ∀ a : Course (Space Ω) m, a.i.length = A →
      AdmissibleRecord W φ q m 2 B J a → ∀ j ≤ a.r.k,
      withinCap a P (rates.height φ β J*a.i.variance) j → priorSafe a P j)
    (hl : s.grid.logPoint 0 ≤ y-Real.log thermalSpan/2) (hu : y < -β*A) (l : ℕ) (hl' : 0 < l) (p : UnitTorus × UnitTorus)
    (hn : (-w.1) = A) (hc : ∀ (g : Gauge W φ m B (-w.1)), (-w.1) = A → A ≤ (-w.1) → ⌊(-w.1)⌋₊ = ⌊A⌋₊ →
    ∀ {j : ℕ} (hj : j < s.grid.k), PointCut.BeforeRecord W φ m B J rates (g.sample w.2.1) j →
      ∀ {y : ℝ} (hy : y ∈ s.grid.arc j), y < -β*(-w.1) →
      (g.sample w.2.1).r.logPoint 0 ≤ y-Real.log thermalSpan/2 →
      ∀ p : ℕ, 0 < p → ∀ x z, Bound ν₀ p (fun u =>
        physicalHeatSmoothedKernel (show 0 < radiusTime y*heatRatio by have := Alarm.Mass.pos y; have := heatRatio_pos; positivity) ((h.contact hj.le hy).field u) (x,z))
        (Arc.weight (Real.exp y) x z*(C*Arc.Scale.price A p/(Real.exp y)^6))) :
    Bound ν₀ l (fun z => physicalHeatSmoothedKernel (Board.Green.ratioCold (h.contact hj.le hy))
      ((h.contact hj.le hy).field z) p)
      (Arc.weight (Real.exp y) p.1 p.2*(C*Arc.Scale.price A l/(Real.exp y)^6)) := by
  subst A
  obtain ⟨hj',hy',_⟩ := h.pulse_arc s le_rfl rfl hj hy hu
  have he := turn_before (s.sample w.2.1) (s.at_length _) (s.valid hx) hv hj' hy' hu hr ht
  refine tube_ratio (a:=h.contact hj.le hy) (S:=radiusTime y) (p:=p) (l:=l)
    (by have := Alarm.Mass.pos y; have := heatRatio_pos; positivity)
    (h.true_arc_time hj.le hy) ?_
  exact hc s rfl le_rfl rfl hj he hy hu (turn_begin s w.2.1 hl) l hl' p.1 p.2


end Room
end Gauge
end Critical.Shield.Method.Vary
end

