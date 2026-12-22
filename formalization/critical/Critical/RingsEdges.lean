import Critical.RingsRegion
import Critical.AlarmBridgePair

/-! No chosen mass curve or implicit-function estimate is required.
The hypotheses below are only on the fast coordinates restricted to
the physical zero set and their vertical transport. -/
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance ringsEdgesInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 216000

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
variable {A R l r κ C T D₀ δ θ : ℝ} {p z p' z' : Record.Box}
  {v : Gauge W φ m B (scale j)} {v' : Gauge W φ m.half B (scale (j+1))}
  {A' : ℝ} {F G : State → Coordinates.Kinetic → Fast}

def ZeroTests (v : Gauge W φ m B (scale j)) (R T : ℝ) (p z : Record.Box)
    (F : State → Coordinates.Kinetic → Fast) (K N δ : ℝ) : Prop := ∀ c : ℝ → ℝ, (∃ H : ℝ≥0, LipschitzWith H c) →
    (∀ t ∈ Icc (0:ℝ) 1, c t ∈ Ioo (low (scale j) T) (high (scale j) T) ∧
      Interior (v.sample (curve j p z (t,c t))) P R 0) →
    ∀ i < count N,
      let a := anchor p z (count N) i
      (∀ t ∈ Icc (0:ℝ) 1, ‖matrix p z (segmentAt (count N) i t)-a‖ ≤ ((scale j)^4)⁻¹) →
      GridLine.Tests (sectionAt j p z F c (count N) i) a
        (GridLine.part (count N) • Secant.normalize N (firstChange j p z) (secondChange p z))
        (GridLine.part (count N) * Secant.weight N (firstChange j p z) (secondChange p z)) K N δ

structure Facets (v : Gauge W φ m B (scale j)) (v' : Gauge W φ m.half B (scale (j+1)))
    (R T : ℝ) (p z p' z' : Record.Box) (F G : State → Coordinates.Kinetic → Fast)
    (K δ κ : ℝ) : Prop where
  lower : v.ZeroTests R T p z F K (scale j) δ
  upper : v'.ZeroTests R T p' z' G K (scale j) δ
  first : Carried v v' R T p p' F G K κ
  second : Carried v v' R T z z' F G K κ

theorem Facets.comparison (h : Facets v v' R T p z p' z' F G K δ κ)
    (w : v.Transverse J R A D₀ T) (w' : v'.Transverse J R A' D₀ T)
    (a : Ends β D₀ j p z) (a' : Ends (β/2) D₀ (j+1) p' z')
    (hk : 1 ≤ K) (hn : 2 ≤ scale j) (hd : 32*D₀ ≤ scale j) :
    Comparison (firstChange j p z) (firstChange (j+1) p' z')
      (secondChange p z) (secondChange p' z') K (scale j) δ κ := by
  have e : Edges v v' R T p z p' z' F G K δ κ :=
    ⟨⟨w.2 a,h.lower⟩,⟨w'.2 a',h.upper⟩,h.first,h.second⟩
  exact e.comparison w.1 w'.1 a a' hk hn hd

end Gauge
end Critical.Shield.Method.Vary

