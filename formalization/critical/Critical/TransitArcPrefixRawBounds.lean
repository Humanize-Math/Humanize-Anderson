import Critical.TransitArcPrefixRawCosts
import Critical.TransitArcPrefixMomentBounds
import Critical.TransitArcRooms

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace Interval
local instance arcRawBudgetInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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

def PrefixRawBounds (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (m : Method s.setup)
    (B γ R T δ ξ : ℝ) : Prop :=
  ∀ D₀ > (0:ℝ), ∀ᶠ J in atTop, ∀ β₀ > (0:ℝ),
    ∃ C₁ α₁ : ℝ, 1 ≤ C₁ ∧ 0 < α₁ ∧ α₁ ≤ β₀ ∧
    ∀ᶠ j in atTop, ∀ {N : ℝ}, N ≤ scale j → scale j ≤ 2*N →
    ∀ g : Gauge W φ m.half B (scale j), ∀ p z : Record.Box, Ends (d.s.β/2) D₀ j p z →
      0 < Meter.arcWeight N j p z (LinearFlow.GridLine.count N) →
      g.PrefixRawCosts R T p z (-γ*N) N δ ξ J C₁ α₁


theorem PrefixRawBounds.promote (h : PrefixRawBounds W φ m B γ R T δ ξ)
    (hξ : 0 < ξ) (hd : δ < 1/200) (hx : 2*ξ+δ < 1/2)
    (hprice : 32*(historyExponent m.half+512) ≤ crudePrice m.half)
    (hclip : OffBall.Clipping W φ (crudePrice m.half+2) (B/2))
    (hcore : ∀ᶠ H in atTop, ∀ᶠ J in atTop, ∀ᶠ N in atTop, Core W φ m.half B J H N)
    (hγ : d.s.β ≤ γ) (hu : γ ≤ 1)
    (hmass : MassWindows W φ m.half B R T κ) (ht : 0 < T) :
    PrefixMomentBounds W φ m B γ R T δ ξ := by
  intro D₀ h₀
  obtain ⟨C,hC,hshort⟩ := hmass D₀ h₀
  obtain ⟨J,h₀',hfree,hJ,hCJ,hTJ⟩ := ((h D₀ h₀).and ((free_levels hclip hcore R).and
    ((eventually_gt_atTop (800:ℝ)).and ((eventually_gt_atTop C).and (eventually_gt_atTop T))))).exists
  obtain ⟨C₀,Z₀,θ₁,rates,hp⟩ := replay_windows W φ m.half B J
  have hb : 0 < d.s.β/2 := half_pos s.beta
  obtain ⟨β₀,hβ₀,href⟩ := Meter.reference_windows (half_pos hb)
    (show 0 ≤ heatCost by unfold heatCost; positivity)
  obtain ⟨C₁,α₁,hC₁,hα₁,hk,h₀'⟩ := h₀' β₀ hβ₀
  obtain ⟨κ₁,hκ₁,hstrip⟩ := Meter.strip_windows (zero_le_one.trans hC₁) hα₁ hξ
  obtain ⟨n₁,hflat⟩ := eventually_atTop.mp
    (href.and (hstrip.and (Meter.flat_window hκ₁ hξ)))
  obtain ⟨n₀,hend⟩ := eventually_atTop.mp (Meter.end_leg_window hb hd hx)
  have hs₀ : Tendsto (fun j => 1/Real.sqrt (scale j)) atTop (𝓝 0) := by
    simpa only [one_div,Pi.inv_apply,Function.comp_def,Real.sqrt_inv,Real.sqrt_zero] using
      scale_tendsto.inv_tendsto_atTop.sqrt
  have hs := hs₀.eventually (ge_mem_nhds (show 0 < (d.s.β/2)/2048 by positivity))
  filter_upwards [scale_tendsto.eventually (eventually_ge_atTop (2*n₁)),
    scale_tendsto.eventually (Room.source_windows W φ m.half B),scale_tendsto.eventually (eventually_ge_atTop (2*n₀)),pin_windows hb hξ,shape_windows hb hξ,h₀',scale_tendsto.eventually hfree,hshort,scale_tendsto.eventually hp,hs,
    scale_tendsto.eventually (side_windows s.half B
      (show 0 ≤ J by linarith only [hJ]) rates),
    scale_tendsto.eventually (first_windows B D₀),scale_tendsto.eventually
      (Trajectory.Body.Link.sufficient D₀ T),scale_tendsto.eventually (eventually_ge_atTop (2:ℝ))]
    with j hw₁ hw₂ hw₀ hpin hshape h₁ hF h₂ h₃ h₄ hsmall h₅ h₆ h₇ N hl hm g a b e hv
  have hN : 1 ≤ N := by linarith only [hm,h₇]
  have hN' := (zero_lt_one.trans_le hN).le
  have h₈ : -γ*N ≤ -(d.s.β/2)*scale j := by
    linarith only [mul_le_mul_of_nonneg_right hγ hN',mul_le_mul_of_nonneg_left hm hb.le]
  have h₉ : -(scale j) ≤ -γ*N := by
    linarith only [hl,mul_le_mul_of_nonneg_right hu hN']
  obtain ⟨hr,hw,hf⟩ := hflat N (by linarith only [hm,hw₁])
  exact (h₁ hl hm g a b e hv).promote hr hk hC₁ hw hf (hw₂ g) hprice hξ
    (hend N (by linarith only [hm,hw₀])) (hpin N hm) (hshape N hm) (g.strip_shot h₉ h₈) h₈ hTJ (hF g)
    e h₆ ht h₄ h₅ hN
    hl hJ hv (h₂ g) hC hCJ (h₃ g).some hsmall

end Batch
end Critical.Shield.Method.Vary
