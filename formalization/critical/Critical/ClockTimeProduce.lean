import Critical.ClockTimeTerms

/-! The local connected estimates are independent of the constants
chosen for the descent. A sufficiently large allowance and a sufficiently
small exponent then work on every large strip. -/
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance singleTimeProduceFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 420000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {β N K B J : ℝ} {q : Plan β} {m : Method q.setup}

local notation "State" => Trajectory.Body
open MeanPath

variable {L M R A u c y t : ℝ} {a : Course (Space Ω) m}
variable {s : Gauge W φ m B L} {x : State} {e : TwoLoop.Endpoint}
open TwoLoop.Return
namespace Gauge

open Outer
open Trajectory (probeValue OperatorReading)
local notation "π₀" => (Seed.product P : Measure (ℕ → Ω))

variable {δ : ℝ} {rates : Contact.Rates} {tail : TailRange}


open TwoLoop.Physical



open TwoLoop.Quadrature

def TreeControl (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (m : Method q.setup) (B J : ℝ)
    (rates : Contact.Rates) : Prop :=
  ∃ C ω : ℝ, 0 < ω ∧ ω ≤ 1 ∧ 256 ≤ C ∧ capAmount rates φ β J ≤ C/2*ω ∧
    2*(|rates.L| *(2*Real.pi)^2) ≤ C ∧
    ∀ᶠ N in atTop, TreeEnvelope W φ m B J N C ω rates

theorem TreeControl.produce (h : TreeControl W φ m B J rates)
    (hb : 0 < B) (hβ : β ≤ 1/100000000) :
    ∃ K₀ δ₀ : ℝ, 0 < δ₀ ∧ ∀ a : Trajectory.Rules, K₀ ≤ a.K → a.δ ≤ δ₀ →
      ∀ R : ℝ, (∀ᶠ N in atTop, Gain W φ m B J R (rates.height φ β J) N a) →
        ∀ᶠ N in atTop, TimedTrees W φ m B J R N a rates := by
  obtain ⟨C,ω,hω,hω',hc,hcap,hk,h⟩ := h
  let D := max (max C (C*TwoLoop.Profile.allowance κ C))
    (max (2*q.setup.loss.K+1) (16*κ))
  have hD₁ : C ≤ D := (le_max_left _ _).trans (le_max_left _ _)
  have hD₂ : C*TwoLoop.Profile.allowance κ C ≤ D := (le_max_right _ _).trans (le_max_left _ _)
  have hD₃ : 2*q.setup.loss.K+1 ≤ D := (le_max_left _ _).trans (le_max_right _ _)
  have hD₄ : 16*κ ≤ D := (le_max_right _ _).trans (le_max_right _ _)
  refine ⟨max D (max (9*D/(4*κ)) ((2*D+9*D^2+60*D^3)/(2*κ))),ω/512,
    by positivity,?_⟩
  intro a ha hd R hg
  obtain ⟨h₁,h₂⟩ := max_le_iff.mp ha
  obtain ⟨h₃,h₄⟩ := max_le_iff.mp h₂
  have hp := κ_pos
  rw [div_le_iff₀ (by positivity),mul_comm a.K] at h₃ h₄
  have hf := eventual_budget hp (by linarith only [hc] : 1 ≤ C) hD₁ hD₂ hD₄ h₁ h₃ h₄ a.power
    (by linarith only [hd,hω'])
  filter_upwards [h,hg,hf,Mesh.log_clearance,eventually_ge_atTop (1024:ℝ)] with N hN hv hbudget hl hn
  exact hN.timed hb hβ hn hl hω hω' hc hcap hk hD₃ a hd hbudget hv

end Gauge
end Critical.Shield.Method.Vary
