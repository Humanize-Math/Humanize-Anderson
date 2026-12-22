import Critical.TransitArcLegPulse
import Critical.TransitArcPrefixSheet

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance arcMeanPrefixInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 270000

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

variable {b : ℝ → State} {a L : Coordinates.Kinetic} {Hs σ : ℝ}
  {pulse₀ : (ℕ → Ω) → UnitTorusOperator}

local notation "law₀" => (Seed.product P : Measure (ℕ → Ω))
local notation "η₀" => constantMode (Seed.copy W 0)

variable {y : ℝ}
local notation "τ" => RealAxis.HeatSymbol.time

theorem prefix_signal (g : v.Shot y) (e : Ends β D₀ j p z)
    (w : Window D₀ T (scale j)) (ht : 0 < T) (hs : 1/Real.sqrt (scale j) ≤ β/1024)
    (hc : ∃ H : ℝ≥0, LipschitzWith H c)
    (hd : ∀ t ∈ Icc (0:ℝ) 1, c t ∈ Ioo (low (scale j) T) (high (scale j) T))
    (hi : i < k) (hn : 0 < N) (hz : 0 < Meter.arcWeight N j p z k) :
    ∀ᵐ r : ℝ, r ∈ Ioo (0:ℝ) 1 →
      Meter.mean law₀ (Meter.residualMark (v.prefixSeries y p z c k i)
        (τ (-y)) (trajectory p z k i) (anchor p z k i) r) =
          Meter.mean law₀ (Meter.tangentEntry (v.prefixSeries y p z c k i r)
            (τ (-y)) (anchor p z k i) (v.prefixPulse y p z c k i r) (anchor p z k i)) +
            Meter.metricSymbol ((Meter.arcWeight N j p z k/N) • normalizedDirection N j p z k) := by
  obtain ⟨M,_,_,hm⟩ := prefix_track g e w ht hs hc hd hi
  filter_upwards [hm.derivative (μ:=law₀)] with r h₀ hr
  obtain ⟨_,h₁⟩ := v.grid_frames g.bound e w ht hs hc hd hi hr
  have hh : ∀ᶠ u in 𝓝 r, Meter.Frame (v.prefixSeries y p z c k i u) (trajectory p z k i u) ∧
      Meter.Secure (v.prefixSeries y p z c k i u) (τ (-y)) (anchor p z k i) M := by
    filter_upwards [h₁,Icc_mem_nhds hr.1 hr.2] with u hu hu'
    exact ⟨hu.1,(hm.safe _ hu').origin⟩
  exact Meter.mean_mark hh (hm.safe _ (Ioo_subset_Icc_self hr)) (hm.marked hr)
    (trajectory_deriv hn hz i r) (h₀ hr)

end Gauge
end Critical.Shield.Method.Vary
