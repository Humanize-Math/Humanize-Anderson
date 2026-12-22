import Critical.TransitArcScalarTerminal
import Critical.TransitArcScalarBoxes
import Critical.TransitArcScalarMove
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance arcScalarFinishInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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

variable {H : ℝ}

theorem Room.scalar_finish (h : g.Room (-M,b r,0))
    (hw : ∀ᶠ u in 𝓝 (-M,b r,(0:State)), g.Room u)
    (hf : HasDerivAt b v₁ r)
    (hs : ∀ᶠ u in 𝓝 r, Meter.Secure (g.gridPhase n₀ (b u)) t₀ a A)
    (hp : ∀ᵐ z ∂law₀, HasDerivAt (fun u => Meter.reaction (g.gridPhase n₀ (b u)) t₀ a z) (Q z) r)
    (hg : Meter.Secure (D₁) t₀ (α₀) M₁)
    (ht : t₀ ≤ 1) (hd : δ < 1/200) (hn : 1 ≤ N) (hm : N ≤ X) (hh : 256 ≤ X)
    (hX : 1/t₀ ≤ X) (hσ : 0 < σ) (hM : M₁ ≤ X)
    (hS : (law₀).real (h.safe n₀)ᶜ*X^32 ≤ 1)
    (hi : Integrable (Meter.moved (D₁) t₀ a Q (α₀)) law₀)
    (hQ : ∀ᵐ z ∂law₀, ‖Meter.moved (D₁) t₀ a Q (α₀) z‖ ≤ σ*X^14)
    (hbal : h.CubicBalance p₀ v₁ L σ (N^(-(2*δ))))
    (hmean : ∀ i j, |Meter.cosine (Meter.mean law₀ (Meter.ordinary (D₁) t₀ (α₀))) i j| ≤
      N^(-(2*δ))/2)
    (hcap : |N*Cubic.Feed.Scalar.mark law₀ (h.terminalChannels p₀ v₁) σ| ≤ H)
    (hL : ‖L‖ ≤ H) :
    let V := h.terminalChannels p₀ v₁
    let T := Meter.moved (D₁) t₀ a Q (α₀)
    Meter.ScalarFinish law₀ (D₁) t₀ (α₀) L T (N*σ) N (Cubic.Feed.Scalar.base law₀ V)
      (Cubic.Feed.Scalar.mark law₀ V σ) (N^(-(2*δ))) H := by
  intro V T
  have hp₀ := zero_lt_one.trans_le hn
  have hc : N*σ/N = σ := by field_simp
  have hu : 0 ≤ N^(-(2*δ))*σ := by positivity
  obtain ⟨he,hv⟩ := h.scalar_terminal p₀ hw hf hs hp hg ht hd hn hm hh hX hσ hM hS hi hQ
  refine ⟨he,hmean,?_,?_,hcap,hL⟩
  · rw [hg.reference_shift hg Q a] at hv
    rw [hc]
    exact hv.trans (by linarith only [hu])
  intro i j
  have hz := hbal.plain p₀ hw hf hs hp hg ht hd hn hm hh hX hσ.le hS hi hQ i j
  have hT : Meter.tangentEntry (D₁) t₀ (α₀) T (α₀) = Meter.signal t₀ (α₀) T := by
    funext k z
    rw [Meter.tangentEntry,Meter.moved_self]
    rfl
  rw [hT,hc]
  exact hz.trans (by linarith only [hu])

end Gauge
end Critical.Shield.Method.Vary
