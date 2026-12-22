import Critical.TransitArcCellSquare

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance firstMarkedInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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

def SquareWindow (s : Gauge W φ m B M) (T N : ℝ) : Prop :=
  ∀ {x : State} {a : Coordinates.Kinetic}, Inside M x →
    x.1 ∈ Ioo (low M T) (high M T) → ‖kinetic x‖ ≤ β/1024 → ‖a‖ ≤ β/1024 →
    firstSpread law₀ (s.firstSquare a x) (N^(1/100:ℝ)) N

theorem square_windows (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (m : Method q.setup) (hB : 0 < B) (T : ℝ) :
    ∀ᶠ j in atTop, ∀ {N : ℝ}, N ≤ scale j → scale j ≤ 2*N →
      ∀ g : Gauge W φ m B (scale j), g.SquareWindow T N := by
  obtain ⟨N₀,h₀⟩ := eventually_atTop.mp (first_square_spread W φ m hB T)
  filter_upwards [scale_tendsto.eventually (eventually_ge_atTop (2*N₀))] with
    j hj N hl hu g x a hx hc hk ha
  exact h₀ N (by linarith only [hj,hu]) (g:=g) hl hu hx hc hk ha

structure FirstMarked (v : Gauge W φ m B (scale j)) (p z : Record.Box) (c : ℝ → ℝ)
    (k i : ℕ) (r N D₁ ε H : ℝ) : Prop where
  bound : 65 ≤ D₁
  size : 1280001 ≤ H
  tiny : ε ≤ 1
  error : let C := N^(1/100:ℝ)
          (4800*C+3*C^2)/Real.sqrt N ≤ ε
  mark : firstSpread law₀ (v.firstMark (anchor p z k i) (normalizedDirection N j p z k)
    (physicalLine j p z c k i) (Meter.arcWeight N j p z k / N) r) (N^(1/100:ℝ)) N

def FirstMarked.moments {D₁ : ℝ} (h : v.FirstMarked p z c k i r N D₁ ε H)
    (e : Ends β D₀ j p z) (w : Window D₀ T (scale j)) (hs : 1/Real.sqrt (scale j) ≤ β/1024)
    (hd : ∀ t ∈ Icc (0:ℝ) 1, c t ∈ Ioo (low (scale j) T) (high (scale j) T))
    (hw : v.SquareWindow T N) (hn : 1 ≤ N) (hi : i < k) (hr : r ∈ Ioo (0:ℝ) 1)
    (hf : v.Line (physicalLine j p z c k i) r (lineSlope j p z k i r)) :
    v.FirstMoments p z c k i r N D₁ ε H := by
  have hr' := Ioo_subset_Icc_self hr
  have hu := segment_mem hi hr'
  exact ⟨N^(1/100:ℝ),Real.one_le_rpow hn (by norm_num),h.bound,h.size,h.tiny,h.error,
    hw (hf.domain r hr') (hd _ hu) ((e.matrix_close hu).trans (w.small.trans hs))
      ((at_node e hi).trans (w.small.trans hs)),h.mark⟩

end Gauge
end Critical.Shield.Method.Vary
