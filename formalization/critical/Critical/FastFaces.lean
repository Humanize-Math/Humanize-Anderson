import Critical.FastSection
import Critical.RingsEdges

/-! The covariance is normalized by the common lower clock N at
both endpoints of a comparison. The map below takes the scaled
covariance and the ten measured kinetic entries to the two outputs. -/
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance fastFacesInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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

variable {ξ : ℝ} {M₀ : ℝ}

def project (N : ℝ) (F : State → Coordinates.Kinetic → Fast)
    (x : State) (_ : Coordinates.Kinetic) := N • Meter.coordinates (F x 0)

def Measured (v : Gauge W φ m B (scale j)) (R T : ℝ) (p z : Record.Box)
    (F : State → Coordinates.Kinetic → Fast) (K N δ D ξ : ℝ) : Prop := ∀ c : ℝ → ℝ, (∃ H : ℝ≥0, LipschitzWith H c) →
    (∀ t ∈ Icc (0:ℝ) 1, c t ∈ Ioo (low (scale j) T) (high (scale j) T) ∧
      Interior (v.sample (curve j p z (t,c t))) P R 0) →
    ∀ i < count N,
      let a := anchor p z (count N) i
      (∀ t ∈ Icc (0:ℝ) 1, ‖matrix p z (segmentAt (count N) i t)-a‖ ≤ ((scale j)^4)⁻¹) →
      Meter.Actual (sectionAt j p z F c (count N) i) a
        (GridLine.part (count N) • Secant.normalize N (firstChange j p z) (secondChange p z))
        (GridLine.part (count N) * Secant.weight N (firstChange j p z) (secondChange p z)) K N δ D ξ

theorem Measured.zero (h : v.Measured R T p z F K N δ D₀ ξ) (hc : Meter.Control D₀ C)
    (hn : 0 < N) (hk : 0 ≤ K) (hb : Meter.Budget C D₀ K N δ ξ)
    (he : Ends β M₀ j p z) (hw : Window M₀ T (scale j)) (hl : N ≤ scale j) :
    v.ZeroTests R T p z (project N F) K N δ := by
  intro c hc' he' i hi a h₀
  have ha := close_zero he hw hi hn hl
  have hp : 0 ≤ GridLine.part (count N) *
      Secant.weight N (firstChange j p z) (secondChange p z) := by
    unfold GridLine.part Secant.weight
    positivity
  exact (h c hc' he' i hi h₀).frozen hc hn hk hp ha hb

structure Samples (v : Gauge W φ m B (scale j)) (v' : Gauge W φ m.half B (scale (j+1)))
    (R T : ℝ) (p z p' z' : Record.Box) (F G : State → Coordinates.Kinetic → Fast)
    (K δ κ D ξ : ℝ) : Prop where
  lower : v.Measured R T p z F K (scale j) δ D ξ
  upper : v'.Measured R T p' z' G K (scale j) δ D ξ
  first : Carried v v' R T p p' (project (scale j) F) (project (scale j) G) K κ
  second : Carried v v' R T z z' (project (scale j) F) (project (scale j) G) K κ

theorem Samples.facets (h : Samples v v' R T p z p' z' F G K δ κ D₀ ξ)
    (hc : Meter.Control D₀ C) (hk : 0 ≤ K) (hb : Meter.Budget C D₀ K (scale j) δ ξ)
    (e : Ends β M₀ j p z) (e' : Ends (β/2) M₀ (j+1) p' z')
    (w : Window M₀ T (scale j)) (w' : Window M₀ T (scale (j+1))) :
    Facets v v' R T p z p' z' (project (scale j) F) (project (scale j) G) K δ κ :=
  ⟨h.lower.zero hc (scale_pos j) hk hb e w le_rfl,
   h.upper.zero hc (scale_pos j) hk hb e' w' (scale_mono (Nat.le_succ j)),
   h.first,h.second⟩

end Gauge
end Critical.Shield.Method.Vary

