import Critical.TransitArcPrefixProfileCosts
import Critical.TransitArcPrefixModeBounds

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace Interval
local instance arcProfileBudgetInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 470000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
local notation "State" => Trajectory.Body

open Trajectory (Rules Chart)

namespace Batch
variable {α B J : ℝ} {d : LocalPlan (α/2)} {s : Seed.Plan d.s.β} {m : Method s.setup}
  {r : Rules} {j : ℕ} {A A' : ℝ}

open Trajectory.Chart MeanPath
variable {u : ℝ}
open Trajectory.Body.Link


open LinearFlow Gauge

variable {R T K δ κ L ξ D U : ℝ}

open Trajectory (StripChain)
variable {γ : ℝ} {q : Plan γ} {e : Method q.setup}
  {F : ℝ → State → Fast} {M N H V : ℝ}

open Trajectory (Slot StripField activeStrip NearLip Ray direction)
local notation "Input" => ℝ × State × State


local notation "ν₀" => (Seed.product P : Measure (ℕ → Ω))
local notation "Modes4" => Grid 4 → (ℕ → Ω) → ℝ
variable {n : ℕ} {w : Input} {a b : ℝ} {C E : ℝ}

variable {γ₁ : ℝ} {q₁ : Plan γ₁} {e₁ : Method q₁.setup}
variable {h : StripRange W φ m B J γ N}
local notation "Point" => StripPoint W φ m B J V N




variable {x y : State} {i : Cutoff}


variable {D₀ : ℝ} {g : Gauge W φ m.half B (scale j)}

def PrefixProfileBounds (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (m : Method s.setup)
    (B γ R T δ ξ : ℝ) : Prop :=
  ∀ D₀ > (0:ℝ), ∃ C₀ Z₀ θ₁, ∃ rates : GridDrop.Rates (d.s.β/2) C₀ Z₀ θ₁,
    ∀ᶠ j in atTop, ∀ {N : ℝ}, N ≤ scale j → scale j ≤ 2*N →
    ∀ g : Gauge W φ m.half B (scale j), ∀ p z : Record.Box, Ends (d.s.β/2) D₀ j p z →
      0 < Meter.arcWeight N j p z (LinearFlow.GridLine.count N) →
      g.PrefixProfileCosts R T p z (-γ*N) N δ ξ rates

theorem PrefixProfileBounds.modes (p : PrefixProfileBounds W φ m B γ R T δ ξ)
    (h₀ : ProfileConstants (d.s.β/2) D K C) (hd : 0 < δ) (hu : δ < 1/200) :
    PrefixModeBounds W φ m B γ R T K δ D ξ := by
  intro D₀ hD
  obtain ⟨C₀,Z₀,θ₁,rates,hp⟩ := p D₀ hD
  refine ⟨C₀,Z₀,θ₁,rates,?_⟩
  filter_upwards [hp,scale_tendsto.eventually (shift_price_window rates),profile_windows hd hu
    (show 1 ≤ K/2 by linarith only [h₀.ample.long]) C] with j hj h₂ h₁ N hl hm g a b e hv
  exact (hj hl hm g a b e hv).modes h₀ (h₁ N hm) h₂ hv

end Batch
end Critical.Shield.Method.Vary
