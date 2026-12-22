import Critical.TangentThirdOperatorPrice
import Critical.TangentThirdNoisePrice

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance thirdMeasuresInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 420000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {β N K B J : ℝ} {q : Plan β} {m : Method q.setup}
  {D : Set ℝ}
local notation "State" => Trajectory.Body
local notation "Input" => ℝ × State × State
open MeanPath
variable {L R A M y : ℝ} {w u : Input} {s : Gauge W φ m B A} {j : ℕ}

open Trajectory (activeStrip stateBox Rules direction velocities)
variable {n : ℕ} {C : ℝ} {r : Rules}

open Tangent Tangent.Match Tangent.Radii
open Lifts (MatrixData)
open Trajectory.Chart (moveCost)
variable {θ g a b d : ℝ} {T : Readings MatrixData}

open Tangent.Origin TwoLoop.Physical

namespace Gauge


namespace Room
local notation "ν₀" => (Seed.product P : Measure (ℕ → Ω))
local notation "I" => Grid 4
variable (h : s.Room w)
open Outer.Modulation
local notation "Op" => UnitTorusOperator
local notation "H" => UnitTorusL2
local notation "e" => torusOperatorMode 1
local notation "ν₁" => Seed.product P

open RealAxis.HeatSymbol Outer Outer.Residual TwoLoop.Return Charge

open Paths Shot Outer.Residual.Touch

open Outer.Start Outer.Residual.ThirdLocal
open Shield.Alarm.OffBall.Collar


open Shield.RollingNoise.Six
open Tangent.Cubic (Price)

theorem third_forms (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (m : Method q.setup) (hprof : m.Profiles) (B J : ℝ) {C : ℝ} (hc : 0 ≤ C)
    (hu : β ≤ 1/100000000) :
    ∀ᶠ N in atTop, ∀ {A θ : ℝ} {s : Gauge W φ m B A} {w : Input} (h : s.Room w),
    w ∈ Plate β J A → ∀ p : Fit N A θ,
    let r := s.scheduled p hu (Nat.zero_le _)
    let σ := Tangent.Radii.radius N A θ 0
    let j := s.grid.firstFace (Real.log σ)
    let a := h.contact r.bound r.arc
    h.Activation j (Real.exp (-β*A)) → (ν₀).real (h.safe j)ᶜ ≤ Real.exp (-100*A) →
    ∀ H₀, FormAt a σ C H₀ →
    (∀ i j, InFourth (ν₁) (responsePair a H₀ i j)) ∧
      Price a.S (root N^(-161:ℤ)) (assembled (ν₁) a.field (responsePair a H₀)) := by
  obtain ⟨d,k,hk,h₀⟩ := third_mesh W φ φ m hprof B J hu
  filter_upwards [h₀,grows.eventually (eventually_ge_atTop (minimum (1/β))),
    grows.eventually (mix_budget k (mul_nonneg zero_le_two hc)),
    grows.eventually (radius_small (half_pos hk) d),grows.eventually (eventually_ge_atTop C),
    grows.eventually (eventually_ge_atTop (angularFee (1/β) C))] with N hm hc' hb hk' hz hy
  intro A θ s w h hw p r σ j a ha he H₀ hH
  obtain ⟨Λ,hs,hf,-,hh⟩ := hm h hw p ha he
  exact hH.priced hs hf hh h.data.g_positive hc' hz hy hk'.2 hb

end Room
end Gauge
end Critical.Shield.Method.Vary
