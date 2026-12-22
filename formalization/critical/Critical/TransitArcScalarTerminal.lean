import Critical.TransitArcScalarPrice
import Critical.TransitArcScalarReal
import Critical.TransitArcScalarRead
import Critical.TransitArcScalarSlot
import Critical.TransitArcMeanApplied
import Critical.TransitArcMeanChannel
import Critical.TransitArcMeanPlain
import Critical.TransitArcMeanMask
import Critical.TransitArcMeanFee

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance arcScalarTerminalInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 380000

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


open Meter.Trace.Growth



open scoped ContinuousMap


open Meter.Drop
variable {E X : ℝ} {g : Gauge W φ m B M}
variable {Z θ₁ : ℝ} {d : GridDrop.Rates β C Z θ₁}

variable {n : ℕ} {Y F : ℝ → Modes.Sample (ℕ → Ω)}

local notation "Input" => ℝ × State × State
variable {w v₀ : Input} {α : ℕ → ℝ} {a₁ a₂ : ℕ → Input} {S : Set (ℕ → Ω)}
open Tangent

variable {v₁ : State}

variable {Q Q' : (ℕ → Ω) → UnitTorusOperator} {t : ℝ}



variable {M₁ : ℝ} (p₀ : g.Shot y)
local notation "n₀" => g.grid.firstFace y
local notation "t₀" => radiusTime y


local notation "α₀" => kinetic (b r)
local notation "D₁" => g.gridPhase n₀ (b r)

theorem Room.scalar_terminal (h : g.Room (-M,b r,0))
    (hw : ∀ᶠ u in 𝓝 (-M,b r,(0:State)), g.Room u)
    (hf : HasDerivAt b v₁ r)
    (hs : ∀ᶠ u in 𝓝 r, Meter.Secure (g.gridPhase n₀ (b u)) t₀ a A)
    (hp : ∀ᵐ z ∂law₀, HasDerivAt (fun u => Meter.reaction (g.gridPhase n₀ (b u)) t₀ a z) (Q z) r)
    (hg : Meter.Secure (D₁) t₀ (α₀) M₁)
    (ht : t₀ ≤ 1) (hd : δ < 1/200) (hn : 1 ≤ N) (hm : N ≤ X) (hh : 256 ≤ X)
    (hX : 1/t₀ ≤ X) (hσ : 0 < σ) (hM : M₁ ≤ X)
    (hS : (law₀).real (h.safe n₀)ᶜ*X^32 ≤ 1)
    (hi : Integrable (Meter.moved (D₁) t₀ a Q (α₀)) law₀)
    (hQ : ∀ᵐ z ∂law₀, ‖Meter.moved (D₁) t₀ a Q (α₀) z‖ ≤ σ*X^14) :
    let V := h.terminalChannels p₀ v₁
    (Meter.reading law₀ N t₀ (D₁) (α₀)).1 = N*Cubic.Feed.Scalar.base law₀ V ∧
    |(Meter.measuredShift law₀ N t₀ a (D₁) Q (α₀)).1 -
      (N*σ)*Cubic.Feed.Scalar.mark law₀ V σ| ≤ N^(-(2*δ))*σ/4 := by
  intro V
  have he := h.terminal_form p₀ hw hf hs hp hg
  have hv := p₀.scalar_ordinary h v₁
  constructor
  · change N*variance (Meter.ordinary (D₁) t₀ (α₀) 0) law₀ = _
    unfold V
    rw [hg.ordinary_cov,Cubic.Feed.Scalar.base_real hv]
  obtain ⟨hu₁,hu₂⟩ := p₀.scalar_slot h (h.safe_meas p₀.bound) hi he
  let f := Meter.ordinary (D₁) t₀ (α₀) 0
  let T := Meter.signal t₀ (α₀) (Meter.moved (D₁) t₀ a Q (α₀)) 0
  have ht₀ : Cubic.Feed.Scalar.mark law₀ V σ =
      2*cov law₀ f ((h.safe n₀).indicator T)/σ :=
    Cubic.Feed.Scalar.mark_real hv ((hg.ordinary_mem 0).integrable (by norm_num))
      (hg.height_price ht hM hh hX) hu₁ hu₂ σ
  rw [ht₀,show N*σ*(2*cov law₀ f ((h.safe n₀).indicator T)/σ) =
      N*(2*cov law₀ f ((h.safe n₀).indicator T)) by field_simp;ring]
  exact Meter.scalar_mixed hd hg ht hM hn hm hh hX hσ.le (h.safe_meas p₀.bound) hS hi hQ

end Gauge
end Critical.Shield.Method.Vary
