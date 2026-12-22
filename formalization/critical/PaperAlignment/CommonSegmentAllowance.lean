import PaperAlignment.CommonSegmentAngular

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance commonSegmentAllowanceInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 270000
open Trajectory.Body.Link LinearFlow Secant Coordinates
namespace Gauge
open Meter.Trace.Growth

/-- Uniform in the physical potential, observation segment, mark and scale.
The variances, wave bounds and Gaussian centering suffice for all band tests. -/
theorem segment_bands {β ξ : ℝ} (hb : 0 < β) (hξ : 0 < ξ) :
    ∀ᶠ N : ℝ in atTop, ∀ {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}
      [IsProbabilityMeasure μ] {G : KineticMatrix} (hG : matrixCube G (1/8))
      {d : Modes.Sample Ω} {t σ : ℝ} {a m : Coordinates.Kinetic} {P : Ω → UnitTorusOperator},
      d.ref.D = (matrixKinetic G hG).D →
      (∀ z, Decay.Prepared (d.V z) (Real.sqrt t) heatCost) →
      Meter.SegmentSafe d t a m (t/(β/2)) → t ≤ 1 → 2*Real.pi*Real.sqrt t ≤ 1 →
      0 < σ → Meter.Mark P →
      (∀ u ∈ Ioo (0:ℝ) 1, Nonempty (Meter.SegmentPinMix μ d t a m P u N ξ σ)) →
      Meter.SegmentBandBounds μ d t a m P N (max (N^ξ) (Meter.lowPrice β)) (N^(2*ξ)*σ) := by
  obtain ⟨C,κ,hC,hκ,h⟩ := Meter.replay_rapid (half_pos hb)
    (show 0 ≤ heatCost by unfold heatCost; positivity)
  let A := C*Real.exp (8*κ)*Outer.Modulation.shellFactor κ
  filter_upwards [eventually_ge_atTop (1:ℝ),
    (tendsto_rpow_atTop hξ).eventually (eventually_ge_atTop (max 65536 (Meter.pinPrice A))),
    (tendsto_rpow_atTop hξ).eventually (eventually_ge_atTop (Meter.shapePrice A))]
    with N hn hi hj
  intro Ω _ μ _ G hG d t σ a m P hD hv hs ht hπ hσ hp hmix
  have hw := hs.origin.positive
  have hr : ∀ u ∈ Icc (0:ℝ) 1, ∀ z, Outer.Residual.Rapid
      (Meter.reaction d t (Meter.segmentAt a m u) z) (Real.sqrt t) C κ := by
    intro u hu z
    exact h (Real.sqrt_pos.mpr hw) (Real.sqrt_le_one.mpr ht) hπ
      (Real.sq_sqrt hw.le).symm.le hG z hD (fun {_ _} hf => hv z hf) (hs _ hu)
  have hc : Meter.SegmentPinBounds μ d t a m P N ξ σ := Or.inr fun u hu _ _ _ _ _ => hmix u hu
  have hf := (Meter.segment_pin_ready hs ht hC hκ hr).increase hi
  have he := hc.thin hf hn hσ hp hξ
  exact (he.bands hj (fun u hu => hs.shape_mean ht hu hC hκ (hr u hu))).bands ht hs hb
    (zero_lt_one.trans_le hn)

#print axioms segment_bands
end Gauge
end Critical.Shield.Method.Vary
