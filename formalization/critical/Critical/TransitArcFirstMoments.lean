import Critical.TransitArcFirstError

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance prefixArcFirstCostsInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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

variable {D₁ ε H : ℝ}

structure FirstWindow (B D M : ℝ) : Prop where
  small : D/M ≤ 1/128
  range : D/M ≤ Meter.radius
  rare : ∀ {N σ l g : ℝ}, 1 ≤ N → N ≤ M → M ≤ 2*N →
      |g| ≤ 800/Real.sqrt N → |σ⁻¹*l| ≤ 800/Real.sqrt N →
      Alarm.Mass.price (capLimit B M) g M ≤ (1/N)^2/4 ∧
      Alarm.Mass.price (|σ⁻¹| * (thresholdSlope M B*|l|)) (σ⁻¹*l) M ≤ (1/N)^2/4

theorem first_windows (B D : ℝ) : ∀ᶠ M in atTop, FirstWindow B D M := by
  have ht : Tendsto (fun M : ℝ => D/M) atTop (𝓝 0) := tendsto_const_nhds.div_atTop tendsto_id
  filter_upwards [ht.eventually (ge_mem_nhds (show (0:ℝ) < 1/128 by norm_num)),
    ht.eventually (ge_mem_nhds Meter.radius_pos),first_prices B] with M h₁ h₂ h₃
  exact ⟨h₁,h₂,h₃⟩

structure FirstMoments (v : Gauge W φ m B (scale j)) (p z : Record.Box) (c : ℝ → ℝ)
    (k i : ℕ) (r N D₁ ε H : ℝ) where
  C : ℝ
  large : 1 ≤ C
  bound : 65 ≤ D₁
  size : 1280001 ≤ H
  tiny : ε ≤ 1
  error : (4800*C+3*C^2)/Real.sqrt N ≤ ε
  square : firstSpread law₀ (v.firstSquare (anchor p z k i) (physicalLine j p z c k i r)) C N
  mark : firstSpread law₀ (v.firstMark (anchor p z k i) (normalizedDirection N j p z k)
    (physicalLine j p z c k i) (Meter.arcWeight N j p z k / N) r) C N

theorem FirstMoments.preamble (h : v.FirstMoments p z c k i r N D₁ ε H)
    (e : Ends β D₀ j p z) (w : Window D₀ T (scale j))
    (hu₀ : FirstWindow B D₀ (scale j))
    (hi : i < k) (hr : r ∈ Ioo (0:ℝ) 1) (hn : 1 ≤ N)
    (hl : N ≤ scale j) (hu : scale j ≤ 2*N) (hw : 0 < Meter.arcWeight N j p z k)
    (hf : v.Line (physicalLine j p z c k i) r (lineSlope j p z k i r))
    (he : ∀ᶠ u in 𝓝 r,
      Meter.Frame (v.samplesAt 0 p z c k i u) (trajectory p z k i u) ∧
      Meter.Safe (v.samplesAt 0 p z c k i u) (v.grid.t 0) (anchor p z k i) M)
    (hp : Meter.Mark pulse₀)
    (hz : ∀ᵐ y ∂law₀, HasDerivAt (fun u => Meter.reaction (v.samplesAt 0 p z c k i u)
      (v.grid.t 0) (anchor p z k i) y) (pulse₀ y) r)
    : v.Preamble p z c k i r N D₁ ε H := by
  have hpos := zero_lt_one.trans_le hn
  have hg := (first_range hpos hl hu (hf.domain _ (Ioo_subset_Icc_self hr))).1
  have hs := line_slope e w (by linarith only [q.short]) hu₀.small hi hr hpos hl hw
  obtain ⟨h₁,h₂⟩ := hu₀.rare hn hl hu hg hs
  obtain ⟨h₃,h₄,h₅⟩ := first_error_cost hn hl h.large h.error h.tiny h.size
  exact first_preamble e w hu₀.small hu₀.range hi hr hpos hl hu hw hf he hp hz h.bound
    (by linarith only [h.size]) h.tiny h₃ h₄ h₅ (div_pos (zero_lt_one.trans_le h.large) hpos)
    (h.square.paid h.large hpos h₁) (h.mark.paid h.large hpos h₂)

end Gauge
end Critical.Shield.Method.Vary
