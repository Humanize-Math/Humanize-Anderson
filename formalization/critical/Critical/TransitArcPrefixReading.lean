import Critical.TransitArcAlignedLaw
import Critical.TransitArcIdentity
import Critical.FastBead

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance arcSampleReadingFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 520000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {β N K B J : ℝ} {q : Plan β} {m : Method q.setup}
local notation "State" => Trajectory.Body
local notation "Input" => ℝ × State × State
open MeanPath
variable {L R A M y : ℝ} {w u : Input} {s : Gauge W φ m B A} {j : ℕ}
open Tangent
namespace Gauge
local notation "ν₀" => (Seed.product P : Measure (ℕ → Ω))
local notation "e₀" => torusOperatorMode 1 (0:Grid 4)

open TwoLoop.Return LinearFlow


open Reset
variable {η C D E : ℝ} {x : State}
local notation "c₀" => Contact (Space Ω) β


variable {g : Gauge W φ m B M}


def prefixReading (g : Gauge W φ m B M) (y N : ℝ) (x : State) (a : Coordinates.Kinetic) :=
  Meter.reading ν₀ N (RealAxis.HeatSymbol.time (-y)) (g.gridPhase (g.grid.firstFace y) x) a

theorem Shot.prefix_eq (p : g.Shot y) (hw : g.Room (-M,x,0)) (N : ℝ) :
    p.rawStrip N (-M,x,0) = g.prefixReading y N x 0 := by
  rw [p.strip_ordinary hw,prefixReading,hw.gridPhase_eq]
  rfl

theorem Shot.aligned_reading (p : s.Shot y) (r : g.Shot y)
    (hw : s.Room (-M,x,0)) (hg : g.Room (-M,x,0))
    (hl : A ≤ M) (he : ⌊M⌋₊ = ⌊A⌋₊) (hx : Trajectory.Body.Safe β J M x) (N : ℝ) :
    p.rawStrip N (-M,x,0) = g.prefixReading y N x 0 := by
  obtain ⟨a,hs⟩ := actual_on g hx (r.sample_face x)
  have h₁ := p.aligned_law r hw hl he hs
  have h₂ := r.nominal_law hg hs
  have hm : Meter.mean ν₀ (fun k => p.harmonic k (-M,x,0)) =
      Meter.mean ν₀ (fun k => r.harmonic k (-M,x,0)) :=
    funext fun k => (h₁ k).integral_eq.trans (h₂ k).integral_eq.symm
  have hv := (h₁ 0).variance_eq.trans (h₂ 0).variance_eq.symm
  rw [← r.prefix_eq hg N]
  unfold Shot.rawStrip Meter.raw
  rw [hm,hv]

end Gauge
end Critical.Shield.Method.Vary
