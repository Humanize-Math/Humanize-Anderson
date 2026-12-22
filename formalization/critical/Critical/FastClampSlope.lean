import Critical.FastClampGauge

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance fastClampSlopeInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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

variable {b : ℝ → State} {a L : Coordinates.Kinetic} {Hs σ : ℝ}
  {pulse₀ : (ℕ → Ω) → UnitTorusOperator}

local notation "law₀" => (Seed.product P : Measure (ℕ → Ω))
local notation "η₀" => constantMode (Seed.copy W 0)

def ModeCosts (v : Gauge W φ m B (scale j)) (R T : ℝ) (p z : Record.Box)
    (K N δ D ξ : ℝ) : Prop :=
  0 < Meter.arcWeight N j p z (count N) →
  ∀ c : ℝ → ℝ, (∃ H : ℝ≥0, LipschitzWith H c) →
    (∀ t ∈ Icc (0:ℝ) 1, c t ∈ Ioo (low (scale j) T) (high (scale j) T) ∧
      Interior (v.sample (curve j p z (t,c t))) P R 0) →
    ∀ i < count N,
      let a := anchor p z (count N) i
      (∀ t ∈ Icc (0:ℝ) 1, ‖matrix p z (segmentAt (count N) i t)-a‖ ≤ ((scale j)^4)⁻¹) →
      ∀ᵐ r : ℝ, r ∈ Ioo (0:ℝ) 1 →
        Nonempty (v.ModeChecks p z c (count N) i r K N δ D ξ)



theorem ModeCosts.spectrum (h : v.ModeCosts R T p z K N δ D₀ ξ)
    (e : Ends β M₀ j p z) (w : Window M₀ T (scale j))
    (hT : 0 < T) (hs : 1/Real.sqrt (scale j) ≤ β/1024)
    (hA : Meter.Trace.Near A) (hf : ReadyMesh β M₀ (K/2) A N δ)
    (hk : Ample (K/2)) (hl : N ≤ scale j) (hu : scale j ≤ 2*N)
    (hD : 0 ≤ D₀) (hD' : D₀ ≤ (K/2)/4) :
    v.Spectrum R T p z K N δ D₀ ξ := by
  intro hw c hc hd i hi a hm
  have he := fun t ht => (hd t ht).1
  filter_upwards [h hw c hc hd i hi hm,v.table_derivatives e w hT hs hc he hi,
    v.line_regular e w hT hc he hi] with r h₁ h₂ h₃ hr
  exact (h₁ hr).some.projection e w hT hs hc he hi hr (h₂ hr) hA hf hk hl hu hD hD'
    hw (hm _ (Ioo_subset_Icc_self hr)) (h₃ hr)

theorem ModeCosts.zero (h : v.ModeCosts R T p z K N δ D₀ ξ)
    (e : Ends β M₀ j p z) (d : v.Transverse J R A M₀ T)
    (hl : N ≤ scale j) (hu : scale j ≤ 2*N) (hs : 1/Real.sqrt (scale j) ≤ β/1024)
    {A' : ℝ} (hA : Meter.Trace.Near A') (hf : ReadyMesh β M₀ (K/2) A' N δ)
    (hk : Ample (K/2)) (hδ : 0 ≤ δ) (hD' : D₀ ≤ (K/2)/4)
    (hc : Meter.Control D₀ C) (hb : Meter.Budget C D₀ K N δ ξ) :
    v.ZeroTests R T p z (project N (v.readings N)) K N δ := by
  have hw := d.1.range
  have ht := d.1.positive
  have hh := h.spectrum e hw ht hs hA hf hk hl hu hc.positive.le hD'
  exact (hh.pricing e hw ht hs hA hf.fine hl hδ).zero e d hf.fine.positive hl hs hc
    (by linarith only [hk.long]) hb

end Gauge
end Critical.Shield.Method.Vary
