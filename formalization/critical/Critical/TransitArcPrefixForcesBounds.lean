import Critical.TransitArcPrefixForces
import Critical.TransitArcPrefixRowBounds

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace Interval
local instance arcForcesBudgetInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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

variable [StandardBorelSpace Ω] [Nonempty Ω]

def PrefixForcesBounds (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (m : Method s.setup)
    (B γ R T δ ξ : ℝ) : Prop :=
  ∀ D₀ > (0:ℝ), ∀ᶠ J in atTop, ∀ β₀ > (0:ℝ),
    ∃ C₁ α₁ : ℝ, 2 ≤ C₁ ∧ 0 < α₁ ∧ α₁ ≤ β₀ ∧
    ∀ᶠ j in atTop, ∀ {N : ℝ}, N ≤ scale j → scale j ≤ 2*N →
    ∀ g : Gauge W φ m.half B (scale j), ∀ p z : Record.Box, Ends (d.s.β/2) D₀ j p z →
      0 < Meter.arcWeight N j p z (LinearFlow.GridLine.count N) →
      g.PrefixForcesCosts R T p z (-γ*N) N δ ξ J C₁ α₁



theorem PrefixForcesBounds.row (h : PrefixForcesBounds W φ m B γ R T δ ξ)
    (hmove : MovingProbes m.half) (htiny : d.s.β ≤ 1/100000000)
    (hγ : 0 < γ) (hu : γ ≤ 1/1000) (ht : 0 < T) (hd : δ < 1/200) :
    PrefixRowBounds W φ m B γ R T δ ξ := by
  intro D₀ h₀
  filter_upwards [h D₀ h₀,eventually_gt_atTop T] with J h₀' hTJ β₀ hβ₀
  have hb : d.s.β/2 ≤ 1/100000000 := (half_le_self s.beta.le).trans htiny
  obtain ⟨C₁,α₁,hC₁,hα₁,hk,h₁⟩ := h₀' β₀ hβ₀
  refine ⟨C₁,α₁,hC₁,hα₁,hk,?_⟩
  obtain ⟨n,hf⟩ := eventually_atTop.mp ((origin_at_base W φ m.half B J hb).and
    (Tangent.Origin.grows.eventually (eventually_ge_atTop (64*(J+40)))))
  filter_upwards [h₁,scale_tendsto.eventually (eventually_ge_atTop (2*n)),
    scale_tendsto.eventually (first_windows B D₀),scale_tendsto.eventually
      (Trajectory.Body.Link.sufficient D₀ T),scale_tendsto.eventually (eventually_ge_atTop (2:ℝ))]
    with j h₂ h₃ h₄ h₅ h₆ N hl hm g a b e hv
  have hN : 1 ≤ N := by linarith only [hm,h₆]
  have hp := zero_le_one.trans hN
  obtain ⟨he,hx⟩ := hf N (by linarith only [hm,h₃])
  have hy : -(scale j)/100 ≤ -γ*N := by
    linarith only [mul_le_mul_of_nonneg_right hu hp,hl,hp]
  exact (h₂ hl hm g a b e hv).row (hβ:=hb) he hmove hy
    (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hγ.le) hp) hTJ e h₅ ht h₄ hN hl hv hd hx

end Batch
end Critical.Shield.Method.Vary
