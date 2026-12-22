import Critical.TransitArcPrefixBand
import Critical.TransitArcPrefixTrialBounds

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace Interval
local instance arcBandBudgetInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 860000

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

def PrefixBandBounds (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (m : Method s.setup)
    (B γ R T ξ H : ℝ) : Prop :=
  ∀ D₀ > (0:ℝ), ∀ᶠ J in atTop, ∀ β₀ > (0:ℝ),
    ∃ C₁ α₁ f : ℝ, 0 < f ∧ f ≤ d.s.β/2/32 ∧ 2 ≤ C₁ ∧ 0 < α₁ ∧ α₁ ≤ β₀ ∧
    ∀ᶠ j in atTop, ∀ {N : ℝ}, N ≤ scale j → scale j ≤ 2*N →
    ∀ g : Gauge W φ m.half B (scale j), ∀ p z : Record.Box, Ends (d.s.β/2) D₀ j p z →
      0 < Meter.arcWeight N j p z (LinearFlow.GridLine.count N) →
      g.PrefixBandCosts R T p z (-γ*N) N ξ J C₁ α₁ f H

theorem PrefixBandBounds.trial (h : PrefixBandBounds W φ m B γ R T ξ H)
    (hfamily : Family m.half) (htiny : d.s.β ≤ 1/100000000)
    (ht : 0 < T) (hd : δ < 1/200)
    (hterm : TerminalWindows W φ m.half B R T κ)
    (hB : 0 < B) (hT : TalentiSharpSobolev4) (hR : 0 ≤ R) (hH : 1 ≤ H) :
    ∃ H', 1 ≤ H' ∧ PrefixTrialBounds W φ m B γ R T δ ξ H' := by
  obtain ⟨H',hh,hH'⟩ := (Meter.leading_bounds.and (eventually_ge_atTop H)).exists
  let V := max H' 102401
  have hb : d.s.β/2 ≤ 1/100000000 := (half_le_self s.beta.le).trans htiny
  have hp := half_pos s.beta
  refine ⟨H',hh.1,?_⟩
  intro D₀ h₀
  obtain ⟨C,hC,hshort⟩ := hterm D₀ h₀
  filter_upwards [h D₀ h₀,eventually_gt_atTop T,
    Room.evidence_windows W φ m.half hfamily hB hT (R:=R)] with J hJ hTJ hli
  intro β₀ hβ₀
  obtain ⟨C₁,α₁,f,hf₁,hf₂,hC₁,hα₁,hk,h₁⟩ := hJ β₀ hβ₀
  refine ⟨C₁,α₁,f,hf₁,hf₂,hC₁,hα₁,hk,?_⟩
  obtain ⟨n,hf⟩ := eventually_atTop.mp ((scalar_at_base W φ m.half hfamily.profiles B J hb).and
    ((Tangent.Origin.grows.eventually (eventually_ge_atTop (8*V^6))).and
    ((Tangent.Origin.grows.eventually (eventually_ge_atTop (320*R))).and
    (Tangent.Cubic.Feed.wide.and ((hli f hf₁ C₁ (by linarith only [hC₁])).and
      (Real.tendsto_log_atTop.eventually (eventually_ge_atTop (100:ℝ))))))))
  filter_upwards [h₁,scale_tendsto.eventually (eventually_ge_atTop (2*n)),
    scale_tendsto.eventually (first_windows B D₀),
    scale_tendsto.eventually (Trajectory.Body.Link.sufficient D₀ T),
    scale_tendsto.eventually (eventually_ge_atTop (800:ℝ)),
    scale_tendsto.eventually (eventually_ge_atTop J),hshort,
    scale_tendsto.eventually (probe_switch_rates W φ m.half B C₁ f hfamily.profiles
      (by linarith only [hb]) hf₁ hf₂),
    scale_tendsto.eventually (Tangent.Cubic.Feed.early (show 0 < d.s.β/2/4 by positivity))]
    with j hu hn hi hw hM hj hq ⟨_,hback⟩ he₀ N hl hm g a b e hv
  obtain ⟨he,hv₀,hN,hwide,hlift,hlog⟩ := hf N (by linarith only [hn,hm])
  exact (hu hl hm g a b e hv).trial (hβ:=hb) he hfamily.moving hTJ e hw ht hi hwide.1 hl hv
    hd (hq g).2 hC (hq g).1 hback hj hM hwide he₀ hR hN hlift hlog hm hh hH' hH
    (le_max_left _ _) (le_max_right _ _) hv₀

end Batch
end Critical.Shield.Method.Vary
