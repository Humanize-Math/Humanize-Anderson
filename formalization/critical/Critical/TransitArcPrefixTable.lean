import Critical.TransitArcStoppedInsertion
import Critical.TransitArcPrefixTrack
import Critical.FastPhysicalTable
import Critical.FastProjectedArc


noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance prefixArcTableInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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

def prefixSeries (v : Gauge W φ m B (scale j)) (y : ℝ)
    (p z : Record.Box) (c : ℝ → ℝ) (k i : ℕ) :=
  v.samplesAt (v.grid.firstFace y) p z c k i

def prefixPulse (v : Gauge W φ m B (scale j)) (y : ℝ)
    (p z : Record.Box) (c : ℝ → ℝ) (k i : ℕ) :=
  Meter.pulse (v.prefixSeries y p z c k i) (τ (-y)) (anchor p z k i)

def prefixTable (v : Gauge W φ m B (scale j)) (y : ℝ)
    (p z : Record.Box) (c : ℝ → ℝ) (k i : ℕ) (u : ℝ) : Meter.Table (ℕ → Ω) :=
  (v.physicalTable p z c k i u).stop (v.grid.firstFace y) y (τ (-y))
    (v.prefixPulse y p z c k i u)

theorem prefix_valid (g : v.Shot y)
    (e : Ends β D₀ j p z) (w : Window D₀ T (scale j))
    (hT : 0 < T) (hs : 1/Real.sqrt (scale j) ≤ β/1024)
    (hc : ∃ L : ℝ≥0, LipschitzWith L c)
    (hd : ∀ t ∈ Icc (0:ℝ) 1, c t ∈ Ioo (low (scale j) T) (high (scale j) T)) (hi : i < k)
    (hu : u ∈ Ioo (0:ℝ) 1) :
    Meter.Table.Valid (v.prefixTable y p z c k i u) (anchor p z k i) := by
  obtain ⟨_,_,_,hr⟩ := prefix_track g e w hT hs hc hd hi
  exact (v.table_valid e w hT hs hc hd hi hu).stopped g.bound g.arc.1
    (hr.safe _ (Ioo_subset_Icc_self hu)) (hr.marked hu)

theorem prefix_transport (g : v.Shot y)
    (e : Ends β D₀ j p z) (w : Window D₀ T (scale j))
    (hT : 0 < T) (hs : 1/Real.sqrt (scale j) ≤ β/1024)
    (hc : ∃ L : ℝ≥0, LipschitzWith L c)
    (hd : ∀ t ∈ Icc (0:ℝ) 1, c t ∈ Ioo (low (scale j) T) (high (scale j) T)) (hi : i < k) :
    ∀ᵐ r : ℝ, r ∈ Ioo (0:ℝ) 1 →
      let b := v.physicalTable p z c k i r
      let l := v.grid.firstFace y
      v.prefixPulse y p z c k i r =ᵐ[ν₀]
        Meter.changeScreen (b.d l) (b.t l) (τ (-y)) (anchor p z k i) (b.P l) := by
  obtain ⟨_,_,_,hr⟩ := prefix_track g e w hT hs hc hd hi
  obtain ⟨_,_,_,hg⟩ := v.grid_regular g.bound e w hT hs hc hd hi
  exact hg.pulse_transport hr

end Gauge
end Critical.Shield.Method.Vary
