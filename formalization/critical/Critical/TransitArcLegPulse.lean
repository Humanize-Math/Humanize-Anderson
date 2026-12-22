import Critical.TransitArcLegGridReader
import Critical.TransitArcLegJet
import Critical.TransitArcPrefixTable

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance arcLegPulseInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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


theorem prefix_reader (g : v.Shot y)
    (e : Ends β D₀ j p z) (w : Window D₀ T (scale j))
    (hT : 0 < T) (hs : 1/Real.sqrt (scale j) ≤ β/1024)
    (hc : ∃ L : ℝ≥0, LipschitzWith L c)
    (hd : ∀ t ∈ Icc (0:ℝ) 1, c t ∈ Ioo (low (scale j) T) (high (scale j) T)) (hi : i < k) :
    ∀ᵐ r : ℝ, r ∈ Ioo (0:ℝ) 1 →
      Nonempty (Meter.KernelReader W (v.prefixPulse y p z c k i r)) := by
  obtain ⟨_,_,_,hr⟩ := prefix_track g e w hT hs hc hd hi
  filter_upwards [hr.derivative (μ:=ν₀)] with r h₀ hu
  refine hr.estimates.choose_spec.reader_jet hu ?_ (h₀ hu)
  intro u h
  have hb : β ≤ 1 := by linarith only [q.short]
  have hu' := segment_mem hi h
  let f := curve j p z (segmentAt k i u,c (segmentAt k i u))
  have hf : Inside (scale j) f :=
    (e.safe w hb hT (lt_add_one T) (_,_) ⟨hu',Ioo_subset_Icc_self (hd _ hu')⟩).toInside
  have hk : ‖kinetic f‖ ≤ β/1024 := (e.matrix_close hu').trans (w.small.trans hs)
  exact (v.room_end hf hk).kernelReader g.bound (hr.safe _ h).origin

end Gauge
end Critical.Shield.Method.Vary
