import Critical.TransitArcCellSpread
import Critical.TransitArcFirstMarked

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance firstCellWindowInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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


def MarkWindow (g : Gauge W φ m B M) (T N J : ℝ) : Prop :=
  ∀ {a L : Coordinates.Kinetic} {b : ℝ → State} {σ r l : ℝ} {Q : (ℕ → Ω) → Op},
      0 < σ → ‖a‖ ≤ β/1024 → ‖L‖ ≤ 1 →
      g.Line b r l → r ∈ Ioo (0:ℝ) 1 →
      (∀ t ∈ Icc (0:ℝ) 1, (b t).1 ∈ Ioo (low M T) (high M T) ∧ ‖kinetic (b t)‖ ≤ β/1024) →
      HasDerivAt (fun u => kinetic (b u)) (σ • L) r →
      |σ⁻¹*l| ≤ 800/Real.sqrt N → MassMotion M N J σ b r →
      (∀ᵐ z ∂law₀, HasDerivAt (fun u => Meter.reaction (g.gridPhase 0 (b u))
        (g.grid.t 0) a z) (Q z) r) →
      firstSpread law₀ (g.firstMark a L b σ r) (N^(1/100:ℝ)) N

theorem mark_windows (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (m : Method q.setup) (hB : 0 < B) (hJ : 800 < J)
    (hT : T ≤ J) :
    ∀ᶠ j in atTop, ∀ {N : ℝ}, N ≤ scale j → scale j ≤ 2*N →
      ∀ g : Gauge W φ m B (scale j), g.MarkWindow T N J := by
  obtain ⟨N₀,h₀⟩ := eventually_atTop.mp (first_mark_spread W φ m hB hJ)
  filter_upwards [scale_tendsto.eventually (eventually_ge_atTop (2*N₀))] with
    j hj N hl hu g a L b σ r l Q
  exact h₀ N (by linarith only [hj,hu]) (g:=g) hl hu hT

structure FirstSlope (j : ℕ) (p z : Record.Box) (c : ℝ → ℝ)
    (k i : ℕ) (r N D₁ ε H J : ℝ) : Prop where
  bound : 65 ≤ D₁
  size : 1280001 ≤ H
  tiny : ε ≤ 1
  error : let C := N^(1/100:ℝ)
          (4800*C+3*C^2)/Real.sqrt N ≤ ε
  slope : MassMotion (scale j) N J (Meter.arcWeight N j p z k / N)
    (physicalLine j p z c k i) r

theorem FirstSlope.marked {D₁ : ℝ} (h : FirstSlope j p z c k i r N D₁ ε H J)
    (e : Ends β D₀ j p z) (w : Window D₀ T (scale j)) (hs : 1/Real.sqrt (scale j) ≤ β/1024)
    (hd : ∀ t ∈ Icc (0:ℝ) 1, c t ∈ Ioo (low (scale j) T) (high (scale j) T))
    (hm : v.MarkWindow T N J) (hfirst : FirstWindow B D₀ (scale j))
    (hn : 0 < N) (hl : N ≤ scale j) (hi : i < k) (hr : r ∈ Ioo (0:ℝ) 1)
    (hw : 0 < Meter.arcWeight N j p z k)
    (hf : v.Line (physicalLine j p z c k i) r (lineSlope j p z k i r))
    (hz : ∀ᵐ y ∂law₀, HasDerivAt (fun u => Meter.reaction (v.samplesAt 0 p z c k i u)
      (v.grid.t 0) (anchor p z k i) y) (pulse₀ y) r) :
    v.FirstMarked p z c k i r N D₁ ε H := by
  have ha := (at_node e hi).trans (w.small.trans hs)
  have hc := line_slope e w (by linarith only [q.short]) hfirst.small hi hr hn hl hw
  refine ⟨h.bound,h.size,h.tiny,h.error,hm (div_pos hw hn) ha
    (normalizedDirection_bound hn j p z k) hf hr ?_ (trajectory_deriv hn hw i r) hc h.slope hz⟩
  intro t ht
  have hh := segment_mem hi ht
  exact ⟨hd _ hh,(e.matrix_close hh).trans (w.small.trans hs)⟩

end Gauge
end Critical.Shield.Method.Vary
