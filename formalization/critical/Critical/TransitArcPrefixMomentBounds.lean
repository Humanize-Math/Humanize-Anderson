import Critical.TransitArcPrefixMomentCosts
import Critical.TransitArcPrefixProfileBounds

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace Interval
local instance arcMomentBudgetInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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

def PrefixMomentBounds (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (m : Method s.setup)
    (B γ R T δ ξ : ℝ) : Prop :=
  ∀ D₀ > (0:ℝ), 
    ∀ᶠ j in atTop, ∀ {N : ℝ}, N ≤ scale j → scale j ≤ 2*N →
    ∀ g : Gauge W φ m.half B (scale j), ∀ p z : Record.Box, Ends (d.s.β/2) D₀ j p z →
      0 < Meter.arcWeight N j p z (LinearFlow.GridLine.count N) →
      g.PrefixMomentCosts R T p z (-γ*N) N δ ξ


theorem PrefixMomentBounds.promote (h : PrefixMomentBounds W φ m B γ R T δ ξ)
    (hmass : MassWindows W φ m.half B R T κ) (ht : 0 < T) :
    PrefixProfileBounds W φ m B γ R T δ ξ := by
  intro D₀ h₀
  obtain ⟨C,hC,hshort⟩ := hmass D₀ h₀
  obtain ⟨J,hJ,hCJ⟩ := ((eventually_gt_atTop (800:ℝ)).and (eventually_gt_atTop C)).exists
  obtain ⟨C₀,Z₀,θ₁,rates,hp⟩ := replay_windows W φ m.half B J
  refine ⟨C₀,Z₀,θ₁,rates,?_⟩
  have hb : 0 < d.s.β/2 := half_pos s.beta
  have hs₀ : Tendsto (fun j => 1/Real.sqrt (scale j)) atTop (𝓝 0) := by
    simpa only [one_div,Pi.inv_apply,Function.comp_def,Real.sqrt_inv,Real.sqrt_zero] using
      scale_tendsto.inv_tendsto_atTop.sqrt
  have hs := hs₀.eventually (ge_mem_nhds (show 0 < (d.s.β/2)/2048 by positivity))
  filter_upwards [h D₀ h₀,hshort,scale_tendsto.eventually hp,hs,
    scale_tendsto.eventually (side_windows s.half B
      (show 0 ≤ J by linarith only [hJ]) rates),
    scale_tendsto.eventually (first_windows B D₀),scale_tendsto.eventually
      (Trajectory.Body.Link.sufficient D₀ T),scale_tendsto.eventually (eventually_ge_atTop (2:ℝ))]
    with j h₁ h₂ h₃ h₄ hsmall h₅ h₆ h₇ N hl hm g a b e hv
  exact (h₁ hl hm g a b e hv).promote e h₆ ht h₄ h₅ (by linarith only [hm,h₇])
    hl hJ hv (h₂ g) hC hCJ (h₃ g).some hsmall

end Batch
end Critical.Shield.Method.Vary
