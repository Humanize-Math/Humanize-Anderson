import Critical.FastMeterSheet
import Critical.TransitArcPrefixCharges

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance prefixArcSheetInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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

variable {y : ℝ}
local notation "τ" => RealAxis.HeatSymbol.time

structure PrefixSheet (v : Gauge W φ m B (scale j)) (p z : Record.Box) (c : ℝ → ℝ)
    (k i : ℕ) (r y K N δ D ξ : ℝ) where
  D₁ : ℝ
  C : ℝ
  ε : ℝ
  H : ℝ
  E : ℕ → ℝ
  F : ℕ → ℝ
  G : ℕ → ℝ
  control : Meter.Control D₁ C
  input : v.Preamble p z c k i r N D₁ ε H
  sector : Sector law₀ (v.prefixTable y p z c k i r) (anchor p z k i)
    (Meter.arcWeight N j p z k) N D ξ ε H
  terminal : Meter.EndTests law₀ (v.prefixSeries y p z c k i) (τ (-y))
               (trajectory p z k i) r (anchor p z k i) (normalizedDirection N j p z k)
               (v.prefixPulse y p z c k i r) (Meter.arcWeight N j p z k) N D₁ ε H
  intervals : Meter.Table.Intervals (v.prefixTable y p z c k i r) law₀ (anchor p z k i)
    (normalizedDirection N j p z k) (Meter.arcWeight N j p z k) N E F G
  window : Meter.Table.Window (v.prefixTable y p z c k i r) law₀ (anchor p z k i)
    (normalizedDirection N j p z k) (Meter.arcWeight N j p z k) N (K/2)
  total : (v.prefixTable y p z c k i r).total law₀ (anchor p z k i)
    (normalizedDirection N j p z k) (Meter.arcWeight N j p z k) N E F G ≤ (K/2)/N*(N^(-δ))
  error : C*(1+H)*ε ≤ (K/2)*(N^(-δ))

theorem PrefixSheet.checked (h : v.PrefixSheet p z c k i r y K N δ D₀ ξ) (g : v.Shot y)
    (e : Ends β M₀ j p z) (w : Window M₀ T (scale j))
    (hT : 0 < T) (hs : 1/Real.sqrt (scale j) ≤ β/1024)
    (hc : ∃ H : ℝ≥0, LipschitzWith H c)
    (hd : ∀ t ∈ Icc (0:ℝ) 1, c t ∈ Ioo (low (scale j) T) (high (scale j) T))
    (hi : i < k) (hr : r ∈ Ioo (0:ℝ) 1)
    (hn : 0 < N) (hz : 0 < Meter.arcWeight N j p z k)
    (hm : ‖matrix p z (segmentAt k i r) - anchor p z k i‖ ≤ ((scale j)^4)⁻¹)
    (hf : v.Line (physicalLine j p z c k i) r (lineSlope j p z k i r))
    (hp : v.Pulses p z c k i r)
    (hd' : ∀ᵐ x ∂law₀, HasDerivAt (fun u =>
      Meter.reaction (v.prefixSeries y p z c k i u) (τ (-y)) (anchor p z k i) x)
        (v.prefixPulse y p z c k i r x) r) :
    let b := v.prefixTable y p z c k i r
    let a := anchor p z k i
    let Z := Meter.arcWeight N j p z k
    Meter.Cumulants law₀ D₀ N Z ξ (b.t b.n) a (b.d b.n) (b.P b.n) ∧
      Nonempty (Meter.Table.Checks b law₀ a (normalizedDirection N j p z k)
        (Meter.bare N j p z k i r) (deriv (Meter.bare N j p z k i) r) Z (K/2) N (N^(-δ))) := by
  obtain ⟨_,h₀⟩ := v.grid_frames (Nat.zero_le _) e w hT hs hc hd hi hr
  obtain ⟨M,_,_,hm'⟩ := prefix_track g e w hT hs hc hd hi
  obtain ⟨_,h₁⟩ := v.grid_frames g.bound e w hT hs hc hd hi hr
  have hv := v.table_valid e w hT hs hc hd hi hr
  let b := v.prefixTable y p z c k i r
  let a := anchor p z k i
  have hg := (prefix_valid g e w hT hs hc hd hi hr).marked _ le_rfl
  have hh : ∀ᶠ u in 𝓝 r, Meter.Frame (v.prefixSeries y p z c k i u) (trajectory p z k i u) ∧
      Meter.Secure (v.prefixSeries y p z c k i u) (τ (-y)) a M := by
    filter_upwards [h₁,Icc_mem_nhds hr.1 hr.2] with u hu hu'
    exact ⟨hu.1,(hm'.safe _ hu').origin⟩
  have hsafe : Meter.Safe (b.d b.n) (b.t b.n) a M := by
    simp only [b,prefixTable,Meter.Table.stop,if_neg (Nat.not_succ_le_self _)]
    exact hm'.safe _ (Ioo_subset_Icc_self hr)
  have hj : Meter.Finish law₀ (b.d b.n) (b.t b.n) a (normalizedDirection N j p z k)
      (b.P b.n) (Meter.arcWeight N j p z k) N h.D₁ h.ε h.H := by
    simp only [b,prefixTable,Meter.Table.stop,if_neg (Nat.not_succ_le_self _)]
    exact h.terminal.finish hh (hm'.safe _ (Ioo_subset_Icc_self hr))
      (hm'.marked hr) (trajectory_deriv hn hz i r) hd'
  have hy := h.sector
  refine ⟨hy.band.cumulants hsafe hg hn hz hj hy.price hy.fee
    hy.width hy.lower hy.upper hy.margin,⟨⟨h.E,h.F,h.G,h.intervals,h.window,h.total,h.D₁,h.C,
      h.ε,h.H,h.control,?_,hj,h.error⟩⟩⟩
  simp only [Meter.Table.data,prefixTable,Meter.Table.stop,if_pos (Nat.zero_le _)]
  exact h.input.close hn hz hr hm hf h₀ (hv.marked _ (Nat.zero_le _)) (hp _ (Nat.zero_le _))

end Gauge
end Critical.Shield.Method.Vary
