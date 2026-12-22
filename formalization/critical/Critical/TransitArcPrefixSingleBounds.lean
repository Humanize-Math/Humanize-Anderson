import Critical.TransitArcPrefixSingleCosts
import Critical.TransitArcPrefixRawBounds

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace Interval
local instance arcSingleBudgetInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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

def PrefixSingleBounds (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (m : Method s.setup)
    (B γ R T δ ξ : ℝ) : Prop :=
  ∀ D₀ > (0:ℝ), ∀ᶠ J in atTop, ∀ β₀ > (0:ℝ),
    ∃ C₁ α₁ : ℝ, 2 ≤ C₁ ∧ 0 < α₁ ∧ α₁ ≤ β₀ ∧
    ∀ᶠ j in atTop, ∀ {N : ℝ}, N ≤ scale j → scale j ≤ 2*N →
    ∀ g : Gauge W φ m.half B (scale j), ∀ p z : Record.Box, Ends (d.s.β/2) D₀ j p z →
      0 < Meter.arcWeight N j p z (LinearFlow.GridLine.count N) →
      g.PrefixSingleCosts R T p z (-γ*N) N δ ξ J C₁ α₁



theorem PrefixSingleBounds.raw (h : PrefixSingleBounds W φ m B γ R T δ ξ)
    (hξ : 0 < ξ) (hγ : d.s.β ≤ γ) (hu : γ ≤ 1) (ht : 0 < T) :
    PrefixRawBounds W φ m B γ R T δ ξ := by
  intro D₀ h₀
  have hb : 0 < d.s.β/2 := half_pos s.beta
  obtain ⟨α₀,hα₀,hwin⟩ := Meter.outer_windows (half_pos hb)
    (show 0 ≤ heatCost by unfold heatCost; positivity) hξ
  filter_upwards [h D₀ h₀] with J hJ β₀ hβ₀
  obtain ⟨C₁,α₁,hC₁,hα₁,hk,h₁⟩ := hJ (min β₀ α₀) (lt_min hβ₀ hα₀)
  obtain ⟨n₁,hf⟩ := eventually_atTop.mp (hwin α₁ hα₁ (hk.trans (min_le_right _ _)) C₁ hC₁)
  refine ⟨C₁,α₁,by linarith only [hC₁],hα₁,hk.trans (min_le_left _ _),?_⟩
  have hs₀ : Tendsto (fun j => 1/Real.sqrt (scale j)) atTop (𝓝 0) := by
    simpa only [one_div,Pi.inv_apply,Function.comp_def,Real.sqrt_inv,Real.sqrt_zero] using
      scale_tendsto.inv_tendsto_atTop.sqrt
  have hs := hs₀.eventually (ge_mem_nhds (show 0 < (d.s.β/2)/1024 by positivity))
  filter_upwards [scale_tendsto.eventually (eventually_ge_atTop (2*n₁)),h₁,hs,
    scale_tendsto.eventually (Trajectory.Body.Link.sufficient D₀ T),
    scale_tendsto.eventually (eventually_ge_atTop (2*Real.pi/(d.s.β/2)))]
    with j hw hj hs' he hπ N hl hm g a b e hv
  have hN : 0 ≤ N := by linarith only [hm,scale_pos j]
  have h₈ : -γ*N ≤ -(d.s.β/2)*scale j := by
    linarith only [mul_le_mul_of_nonneg_right hγ hN,mul_le_mul_of_nonneg_left hm hb.le]
  have h₉ : -(scale j) ≤ -γ*N := by
    linarith only [hl,mul_le_mul_of_nonneg_right hu hN]
  have hp := (div_le_iff₀ hb).mp hπ
  rw [mul_comm (scale j)] at hp
  exact (hj hl hm g a b e hv).raw (g.strip_shot h₉ h₈) h₈ hp e he ht hs'
    (hf N (by linarith only [hm,hw]))

end Batch
end Critical.Shield.Method.Vary
