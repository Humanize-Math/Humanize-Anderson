import Critical.TransitArcCellPrice

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance firstCellInputInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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

open Critical.Trajectory.FirstContact.Outer.Residual
local notation "Op" => UnitTorusOperator

local notation "H₀" => UnitTorusL2
local notation "P₀" => Seed.product P
variable {D' ε H E : ℝ} {n : ℕ}


variable {f g : H₀} {x' : State} {d : ℝ} {a₁ a₂ : UnitTorus}


local notation "Z₀" => Tape 0


structure NaturalFirst (j : ℕ) (p z : Record.Box) (c : ℝ → ℝ)
    (k i : ℕ) (r N D₁ ε H J : ℝ) : Prop where
  bound : 65 ≤ D₁
  size : 1280001 ≤ H
  tiny : ε ≤ 1
  error : arcFee N ≤ ε
  slope : cellMassSpeed (scale j) N J (Meter.arcWeight N j p z k / N)
    (physicalLine j p z c k i) r

variable {D₁ : ℝ}

theorem NaturalFirst.margin (h : NaturalFirst j p z c k i r N D₁ ε H J)
    (hn : 1 ≤ N) (hl : N ≤ scale j)
    (hm : ‖matrix p z (segmentAt k i r) - anchor p z k i‖ ≤ ((scale j)^4)⁻¹) :
    2048*‖trajectory p z k i r - anchor p z k i‖ ≤ ε :=
  (mul_le_mul_of_nonneg_left hm (by norm_num : (0:ℝ) ≤ 2048)).trans
    ((arcFee_margin hn hl).trans h.error)

theorem NaturalFirst.preamble (h : NaturalFirst j p z c k i r N D₁ ε H J)
    (e : Ends β D₀ j p z) (w : Window D₀ T (scale j)) (hs : 1/Real.sqrt (scale j) ≤ β/1024)
    (hd : ∀ t ∈ Icc (0:ℝ) 1, c t ∈ Ioo (low (scale j) T) (high (scale j) T))
    (hsq : v.SquareWindow T N) (hm : v.MarkWindow T N J)
    (hu₀ : FirstWindow B D₀ (scale j))
    (hi : i < k) (hr : r ∈ Ioo (0:ℝ) 1) (hn : 1 ≤ N)
    (hl : N ≤ scale j) (hu : scale j ≤ 2*N) (hw : 0 < Meter.arcWeight N j p z k)
    (hf : v.Line (physicalLine j p z c k i) r (lineSlope j p z k i r))
    (he : ∀ᶠ u in 𝓝 r,
      Meter.Frame (v.samplesAt 0 p z c k i u) (trajectory p z k i u) ∧
      Meter.Safe (v.samplesAt 0 p z c k i u) (v.grid.t 0) (anchor p z k i) M)
    (hp : Meter.Mark pulse₀)
    (hz : ∀ᵐ y ∂law₀, HasDerivAt (fun u => Meter.reaction (v.samplesAt 0 p z c k i u)
      (v.grid.t 0) (anchor p z k i) y) (pulse₀ y) r) :
    v.Preamble p z c k i r N D₁ ε H := by
  have hpos := zero_lt_one.trans_le hn
  have ha := (at_node e hi).trans (w.small.trans hs)
  have hc := line_slope e w (by linarith only [q.short]) hu₀.small hi hr hpos hl hw
  have hm' := MarkWindow.normal hm hn (div_pos hw hpos) ha (normalizedDirection_bound hpos j p z k)
    hf hr (fun t ht => ⟨hd _ (segment_mem hi ht),
      (e.matrix_close (segment_mem hi ht)).trans (w.small.trans hs)⟩)
    (trajectory_deriv hpos hw i r) hc h.slope hz
  have hr' := Ioo_subset_Icc_self hr
  have hu' := segment_mem hi hr'
  have hsq' := (hsq (hf.domain r hr') (hd _ hu')
    ((e.matrix_close hu').trans (w.small.trans hs)) ha).increase (by positivity)
    (Real.rpow_le_rpow_of_exponent_le hn (by norm_num : (1/100:ℝ) ≤ 49/100)) hpos
  have hg := (first_range hpos hl hu (hf.domain _ hr')).1
  obtain ⟨h₁,h₂⟩ := hu₀.rare hn hl hu hg hc
  obtain ⟨h₃,h₄,h₅⟩ := arcFee_prices hn hl h.error h.tiny h.size
  have hh := Real.one_le_rpow hn (by norm_num : (0:ℝ) ≤ 49/100)
  exact first_preamble e w hu₀.small hu₀.range hi hr hpos hl hu hw hf he hp hz h.bound
    (by linarith only [h.size]) h.tiny h₃ h₄ h₅ (div_pos (zero_lt_one.trans_le hh) hpos)
    (hsq'.paid hh hpos h₁) (hm'.paid hh hpos h₂)

end Gauge
end Critical.Shield.Method.Vary
