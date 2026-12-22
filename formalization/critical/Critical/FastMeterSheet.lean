import Critical.FastDropPhysical
import Critical.FastColumnCumulants

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance fastMeterSheetInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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

/-- The angular restrictions are only imposed for the terminal sample.
No derivative of a mixed moment is required as data. -/
structure Sector (μ : Measure Ω) (b : Meter.Table Ω) (a : Coordinates.Kinetic)
    (Z N D ξ ε H : ℝ) where
  lower : 1/D + Meter.firstCost D N ξ a ≤ N*Meter.primary μ (b.d b.n) (b.t b.n) a
  upper : N*Meter.primary μ (b.d b.n) (b.t b.n) a + Meter.firstCost D N ξ a ≤ D
  margin : ‖a‖+ε+Meter.firstCost D N ξ a ≤ Meter.radius
  width : ε+1024*H ≤ D*N^ξ
  α : ℝ
  γ : ℝ
  price : Meter.shellConstant*α ≤ D*N^ξ
  fee : Meter.shellConstant*γ ≤ D*N^(2*ξ)*(Z/N)
  band : Meter.BandBounds μ (b.d b.n) (b.t b.n) a (b.P b.n) N α γ

structure Sheet (v : Gauge W φ m B (scale j)) (p z : Record.Box) (c : ℝ → ℝ)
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
  connected : let b := v.physicalTable p z c k i r
              ∀ n < b.n, Meter.Contractions law₀ (b.d n) (b.t n) (b.t (n+1))
                (anchor p z k i) (normalizedDirection N j p z k)
                (b.P n) (Meter.arcWeight N j p z k / N) (b.duration n) (E n)
  charges : v.GridCharges p z c k i r (normalizedDirection N j p z k)
    (Meter.arcWeight N j p z k / N) F G
  window : Meter.Table.Window (v.physicalTable p z c k i r) law₀ (anchor p z k i)
    (normalizedDirection N j p z k) (Meter.arcWeight N j p z k) N (K/2)
  total : (v.physicalTable p z c k i r).total law₀ (anchor p z k i)
    (normalizedDirection N j p z k) (Meter.arcWeight N j p z k) N E F G ≤ (K/2)/N*(N^(-δ))
  error : C*(1+H)*ε ≤ (K/2)*(N^(-δ))

theorem Sheet.checked (h : v.Sheet p z c k i r K N δ D₀ ξ)
    (e : Ends β M₀ j p z) (w : Window M₀ T (scale j))
    (hT : 0 < T) (hs : 1/Real.sqrt (scale j) ≤ β/1024)
    (hc : ∃ H : ℝ≥0, LipschitzWith H c)
    (hd : ∀ t ∈ Icc (0:ℝ) 1, c t ∈ Ioo (low (scale j) T) (high (scale j) T))
    (hi : i < k) (hr : r ∈ Ioo (0:ℝ) 1)
    (hn : 0 < N) (hz : 0 < Meter.arcWeight N j p z k)
    (hm : ‖matrix p z (segmentAt k i r) - anchor p z k i‖ ≤ ((scale j)^4)⁻¹)
    (hf : v.Line (physicalLine j p z c k i) r (lineSlope j p z k i r))
    (hp : v.Pulses p z c k i r) :
    let b := v.physicalTable p z c k i r
    let a := anchor p z k i
    let Z := Meter.arcWeight N j p z k
    Meter.Cumulants law₀ D₀ N Z ξ (b.t b.n) a (b.d b.n) (b.P b.n) ∧
      Nonempty (Meter.Table.Checks b law₀ a (normalizedDirection N j p z k)
        (Meter.bare N j p z k i r) (deriv (Meter.bare N j p z k i) r) Z (K/2) N (N^(-δ))) := by
  obtain ⟨_,h₀⟩ := v.grid_frames (Nat.zero_le _) e w hT hs hc hd hi hr
  obtain ⟨_,h₁⟩ := v.grid_frames le_rfl e w hT hs hc hd hi hr
  have hv := v.table_valid e w hT hs hc hd hi hr
  have hg := hv.marked _ le_rfl
  have hj := h.terminal.finish (h₁.mono fun _ hu => ⟨hu.1,hu.2.origin⟩)
    h₁.self_of_nhds.2 hg (trajectory_deriv hn hz i r) (hp _ le_rfl)
  have hy := h.sector
  refine ⟨hy.band.cumulants h₁.self_of_nhds.2 hg hn hz hj hy.price hy.fee
    hy.width hy.lower hy.upper hy.margin,⟨⟨h.E,h.F,h.G,?_,h.window,h.total,h.D₁,h.C,
      h.ε,h.H,h.control,?_,hj,h.error⟩⟩⟩
  · exact h.charges.intervals e w hT hs hc hd hi hr hp rfl h.connected
  exact h.input.close hn hz hr hm hf h₀ (hv.marked _ (Nat.zero_le _)) (hp _ (Nat.zero_le _))

end Gauge
end Critical.Shield.Method.Vary

