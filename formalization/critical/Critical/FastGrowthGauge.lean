import Critical.FastGrowthMesh

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance fastGrowthGaugeInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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

open Meter.Trace.Growth

/-- Only the measured modewise projection error and the local activation
error are billed. No intermediate bound for the differentiated variance
is assumed. -/
structure Projection (v : Gauge W φ m B (scale j)) (p z : Record.Box) (c : ℝ → ℝ)
    (k i : ℕ) (r K N δ D ξ : ℝ) where
  D₁ : ℝ
  C : ℝ
  ε : ℝ
  H : ℝ
  E : ℕ → ℝ
  F : ℕ → ℝ
  G : ℕ → ℝ
  control : Meter.Control D₁ C
  input : v.Preamble p z c k i r N D₁ ε H
  sector : Sector law₀ (v.physicalTable p z c k i r) (anchor p z k i)
    (Meter.arcWeight N j p z k) N D ξ ε H
  terminal : let b := v.physicalTable p z c k i r
             Meter.EndTests law₀ (v.samplesAt v.grid.k p z c k i) v.acquisition
               (trajectory p z k i) r (anchor p z k i) (normalizedDirection N j p z k)
               (b.P b.n) (Meter.arcWeight N j p z k) N D₁ ε H
  profiles : let b := v.physicalTable p z c k i r
              ∀ n < b.n, Meter.Trace.Remainder law₀ (b.d n) (b.t n) (b.t (n+1))
                (b.time n) (b.time (n+1)) (anchor p z k i) (normalizedDirection N j p z k)
                (b.P n) (Meter.arcWeight N j p z k / N) (E n)
  charges : v.GridCharges p z c k i r (normalizedDirection N j p z k)
    (Meter.arcWeight N j p z k / N) F G
  window : Meter.Table.Window (v.physicalTable p z c k i r) law₀ (anchor p z k i)
    (normalizedDirection N j p z k) (Meter.arcWeight N j p z k) N (K/2)
  paid : ∑ n ∈ Finset.range v.grid.k, balance E F G n ≤ (K/2)/N*(N^(-δ))/2
  error : C*(1+H)*ε ≤ (K/2)*(N^(-δ))


theorem Projection.sheet (h : v.Projection p z c k i r K N δ D₀ ξ)
    (e : Ends β M₀ j p z) (w : Window M₀ T (scale j))
    (hT : 0 < T) (hs : 1/Real.sqrt (scale j) ≤ β/1024)
    (hc : ∃ H : ℝ≥0, LipschitzWith H c)
    (hd : ∀ t ∈ Icc (0:ℝ) 1, c t ∈ Ioo (low (scale j) T) (high (scale j) T))
    (hi : i < k) (hr : r ∈ Ioo (0:ℝ) 1) (hp : v.Pulses p z c k i r)
    (hA : Meter.Trace.Near A) (hf : Fine β M₀ (K/2) A N δ)
    (hl : N ≤ scale j) (hδ : 0 ≤ δ) : Nonempty (v.Sheet p z c k i r K N δ D₀ ξ) := by
  let S := v.physicalTable p z c k i r
  let a := anchor p z k i
  let L := normalizedDirection N j p z k
  let Z := Meter.arcWeight N j p z k
  have hh : Meter.Trace.Growth.Account S law₀ a L Z N (K/2) (net β M₀/N) A (N^(-δ)) h.E h.F h.G :=
    ⟨hA,v.table_valid e w hT hs hc hd hi hr,hf.at_mesh e hi hl,h.window,h.profiles,
      h.paid,Real.rpow_le_one_of_one_le_of_nonpos hf.large (neg_nonpos.mpr hδ)⟩
  have hg := h.charges.intervals e w hT hs hc hd hi hr hp rfl hh.connected
  exact ⟨⟨h.D₁,h.C,h.ε,h.H,posted S law₀ a L Z N A h.E,h.F,h.G,h.control,h.input,h.sector,
    h.terminal,hh.connected,h.charges,h.window,hh.total hg hf.price,h.error⟩⟩

def Spectrum (v : Gauge W φ m B (scale j)) (R T : ℝ) (p z : Record.Box)
    (K N δ D ξ : ℝ) : Prop :=
  0 < Meter.arcWeight N j p z (count N) →
  ∀ c : ℝ → ℝ, (∃ H : ℝ≥0, LipschitzWith H c) →
    (∀ t ∈ Icc (0:ℝ) 1, c t ∈ Ioo (low (scale j) T) (high (scale j) T) ∧
      Interior (v.sample (curve j p z (t,c t))) P R 0) →
    ∀ i < count N,
      let a := anchor p z (count N) i
      (∀ t ∈ Icc (0:ℝ) 1, ‖matrix p z (segmentAt (count N) i t)-a‖ ≤ ((scale j)^4)⁻¹) →
      ∀ᵐ r : ℝ, r ∈ Ioo (0:ℝ) 1 →
        Nonempty (v.Projection p z c (count N) i r K N δ D ξ)


theorem Spectrum.pricing (h : v.Spectrum R T p z K N δ D₀ ξ)
    (e : Ends β M₀ j p z) (w : Window M₀ T (scale j))
    (hT : 0 < T) (hs : 1/Real.sqrt (scale j) ≤ β/1024)
    (hA : Meter.Trace.Near A) (hf : Fine β M₀ (K/2) A N δ)
    (hl : N ≤ scale j) (hδ : 0 ≤ δ) : v.Pricing R T p z K N δ D₀ ξ := by
  intro hw c hc hd i hi a hm
  have he := fun t ht => (hd t ht).1
  filter_upwards [h hw c hc hd i hi hm,v.table_derivatives e w hT hs hc he hi] with r h₁ h₂ hr
  exact (h₁ hr).some.sheet e w hT hs hc he hi hr (h₂ hr) hA hf hl hδ

end Gauge
end Critical.Shield.Method.Vary
