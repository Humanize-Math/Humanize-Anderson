import Critical.TransitArcPrefixReading
import Critical.TransitArcPrefixTrack
import Critical.FastPhysicalTable
import Critical.FastProjectedArc


noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance prefixArcProjectedInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 670000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {β N K B J : ℝ} {q : Plan β} {m : Method q.setup}
  {D : Set ℝ}
local notation "State" => Trajectory.Body
open MeanPath
namespace Gauge
variable (s : Gauge W φ m B N) {M : ℝ} {x : State} {j : ℕ} {u : ℝ}


open Trajectory.Body.Link LinearFlow LinearFlow.GridLine Secant Coordinates
variable {A R l r κ C T D₀ δ θ ξ M₀ : ℝ} {p z p' z' : Record.Box}
  {v : Gauge W φ m B (scale j)} {v' : Gauge W φ m.half B (scale (j+1))}
  {c : ℝ → ℝ} {k i : ℕ}

variable {y : ℝ} {a : Coordinates.Kinetic}
local notation "τ" => RealAxis.HeatSymbol.time

local notation "ν₀" => (Seed.product P : Measure (ℕ → Ω))

def PrefixArc (v : Gauge W φ m B (scale j)) (R T : ℝ) (p z : Record.Box)
    (y K N δ D ξ : ℝ) : Prop := ∀ c : ℝ → ℝ, (∃ H : ℝ≥0, LipschitzWith H c) →
    (∀ t ∈ Icc (0:ℝ) 1, c t ∈ Ioo (low (scale j) T) (high (scale j) T) ∧
      MeanPath.Interior (v.sample (curve j p z (t,c t))) P R 0) →
    ∀ i < count N,
      let a := anchor p z (count N) i
      (∀ t ∈ Icc (0:ℝ) 1, ‖matrix p z (segmentAt (count N) i t)-a‖ ≤ ((scale j)^4)⁻¹) →
      Meter.ProjectedArc ν₀ (v.samplesAt (v.grid.firstFace y) p z c (count N) i)
        (τ (-y)) j p z (count N) i K N δ D ξ

theorem PrefixArc.measured (h : v.PrefixArc R T p z y K N δ D₀ ξ) (g : v.Shot y)
    (e : Ends β M₀ j p z) (w : Window M₀ T (scale j))
    (hT : 0 < T) (hn : 0 < N) (hs : 1/Real.sqrt (scale j) ≤ β/1024) :
    v.Measured R T p z (v.prefixReading y N) K N δ D₀ ξ := by
  intro c hc hd i hi a hm
  obtain ⟨_,_,_,hr⟩ := prefix_track g e w hT hs hc (fun t ht => (hd t ht).1) hi
  have hb : β ≤ 1 := by linarith only [q.short]
  have h₀ := (h c hc hd i hi hm).costs hr hn e w hb hi
  exact (h₀.orbit hr).actual hn

end Gauge
end Critical.Shield.Method.Vary
