import Critical.TransitArcPrefixSpanCosts
import Critical.TransitArcPrefixSingleBounds

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace Interval
local instance arcSpanBudgetInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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

def PrefixSpanBounds (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (m : Method s.setup)
    (B γ R T δ ξ : ℝ) : Prop :=
  ∀ D₀ > (0:ℝ), ∀ᶠ J in atTop, ∀ β₀ > (0:ℝ),
    ∃ C₁ α₁ : ℝ, 2 ≤ C₁ ∧ 0 < α₁ ∧ α₁ ≤ β₀ ∧
    ∀ᶠ j in atTop, ∀ {N : ℝ}, N ≤ scale j → scale j ≤ 2*N →
    ∀ g : Gauge W φ m.half B (scale j), ∀ p z : Record.Box, Ends (d.s.β/2) D₀ j p z →
      0 < Meter.arcWeight N j p z (LinearFlow.GridLine.count N) →
      g.PrefixSpanCosts R T p z (-γ*N) N δ ξ J C₁ α₁



theorem PrefixSpanBounds.single (h : PrefixSpanBounds W φ m B γ R T δ ξ)
    (b : Family m) (hB : 0 < B) (hT : TalentiSharpSobolev4)
    (hξ : 0 < ξ) (hξ' : ξ ≤ 1/4) (hd : δ < 1/200) (hγ : d.s.β < γ) (hu : γ ≤ 1/1000) (ht : 0 < T) :
    PrefixSingleBounds W φ m B γ R T δ ξ := by
  intro D₀ h₀
  have hb : 0 < d.s.β/2 := half_pos s.beta
  obtain ⟨a₀,ha₀,hready⟩ := Room.motion_ready W φ m.half b.half.profiles B hξ
    (by linarith only [hξ'])
  obtain ⟨a₁,ha₁,hmean⟩ := Meter.mean_windows (half_pos hb)
    (show 0 ≤ heatCost by unfold heatCost; positivity) hξ hξ' hd
  obtain ⟨a₂,ha₂,hcost⟩ := Meter.signal_windows (half_pos hb)
    (show 0 ≤ heatCost by unfold heatCost; positivity) hξ hξ' hd
  filter_upwards [h D₀ h₀,Room.span_columns W φ m.half b.half hB hT R hξ,
    eventually_gt_atTop T] with J hJ h₁ hJT β₀ hβ₀
  obtain ⟨α₀,hα₀,hwin⟩ := h₁
  obtain ⟨C₁,α₁,hC₁,hα₁,hk,h₂⟩ := hJ (min β₀ (min α₀ (min a₀ (min a₁ a₂))))
    (lt_min hβ₀ (lt_min hα₀ (lt_min ha₀ (lt_min ha₁ ha₂))))
  have hmin := hk.trans (min_le_right _ _)
  have hmin' := hmin.trans (min_le_right _ _)
  have hmin'' := hmin'.trans (min_le_right _ _)
  obtain ⟨n₁,hf⟩ := eventually_atTop.mp
    ((hwin α₁ hα₁ (hmin.trans (min_le_left _ _)) C₁ hC₁).and
      ((hready α₁ hα₁ (hmin'.trans (min_le_left _ _)) C₁ hC₁).and
        ((hmean α₁ hα₁ (hmin''.trans (min_le_left _ _)) C₁ hC₁).and
          (hcost α₁ hα₁ (hmin''.trans (min_le_right _ _))))))
  refine ⟨C₁,α₁,hC₁,hα₁,hk.trans (min_le_left _ _),?_⟩
  have hs₀ : Tendsto (fun j => 1/Real.sqrt (scale j)) atTop (𝓝 0) := by
    simpa only [one_div,Pi.inv_apply,Function.comp_def,Real.sqrt_inv,Real.sqrt_zero] using
      scale_tendsto.inv_tendsto_atTop.sqrt
  have hs := hs₀.eventually (ge_mem_nhds (show 0 < (d.s.β/2)/1024 by positivity))
  filter_upwards [scale_tendsto.eventually (eventually_ge_atTop (2*n₁)),h₂,hs,
    scale_tendsto.eventually (Trajectory.Body.Link.sufficient D₀ T),
    scale_tendsto.eventually (eventually_ge_atTop (Real.log 32))]
    with j hw hj hs' he hlog N hl hm g a z e hv
  have hN : 0 < N := by linarith only [hm,scale_pos j]
  have h₈ : -γ*N < -(d.s.β/2)*scale j := by
    linarith only [mul_lt_mul_of_pos_right hγ hN,mul_le_mul_of_nonneg_left hm hb.le]
  have h₉ : -(scale j)+Real.log 32/2 ≤ -γ*N := by
    linarith only [hlog,hl,hN,mul_le_mul_of_nonneg_right hu hN.le]
  have h₁₀ : -(scale j) ≤ -γ*N := by
    linarith only [h₉,Real.log_nonneg (by norm_num : (1:ℝ) ≤ 32)]
  obtain ⟨hf₁,hf₂,hf₃,hf₄⟩ := hf N (by linarith only [hm,hw])
  exact (hj hl hm g a z e hv).single (g.strip_shot h₁₀ h₈.le) h₉ h₈ e he ht hJT hs'
    hl hm hf₁ hf₂ hf₃ hf₄ hv

theorem PrefixSpanBounds.raw (h : PrefixSpanBounds W φ m B γ R T δ ξ)
    (b : Family m) (hB : 0 < B) (hT : TalentiSharpSobolev4)
    (hξ : 0 < ξ) (hξ' : ξ ≤ 1/4) (hd : δ < 1/200) (hγ : d.s.β < γ) (hu : γ ≤ 1/1000) (ht : 0 < T) :
    PrefixRawBounds W φ m B γ R T δ ξ :=
  (h.single b hB hT hξ hξ' hd hγ hu ht).raw hξ hγ.le (by linarith only [hu]) ht

end Batch
end Critical.Shield.Method.Vary
