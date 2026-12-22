import PaperAlignment.ShapeAlarmCubicMesh
import PaperAlignment.ShapeAlarmCubicLeading
import Critical.TangentThirdMeasures
import Critical.TangentThirdNoisePrice

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance instShapeAlarmCubicMeasures : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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


theorem segment_third_forms (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (η ξ : UnitTorusMollifier) (m : Method q.setup) (hprof : m.Profiles) (B J : ℝ) {C : ℝ} (hc : 0 ≤ C)
    (hu : β ≤ 1/100000000) :
    ∀ᶠ N in atTop, ∀ {t₀ : ℝ} (ht₀ : t₀ ∈ Icc (0:ℝ) 1),
    let φ := Critical.TwoLoop.Return.FinitePart.segment η ξ t₀ ht₀
    ∀ {A θ : ℝ} {s : Gauge W φ m B A} {w : Input} (h : s.Room w),
    w ∈ Plate β J A → ∀ p : Fit N A θ,
    let r := s.scheduled p hu (Nat.zero_le _)
    let σ := Tangent.Radii.radius N A θ 0
    let j := s.grid.firstFace (Real.log σ)
    let a := h.contact r.bound r.arc
    h.Activation j (Real.exp (-β*A)) → (ν₀).real (h.safe j)ᶜ ≤ Real.exp (-100*A) →
    ∀ H₀, FormAt a σ C H₀ →
    (∀ i j, InFourth (ν₁) (responsePair a H₀ i j)) ∧
      Price a.S (root N^(-161:ℤ)) (assembled (ν₁) a.field (responsePair a H₀)) := by
  obtain ⟨d,k,hk,h₀⟩ := segment_third_mesh W η ξ m hprof B J hu
  filter_upwards [h₀,grows.eventually (eventually_ge_atTop (minimum (1/β))),
    grows.eventually (mix_budget k (mul_nonneg zero_le_two hc)),
    grows.eventually (radius_small (half_pos hk) d),grows.eventually (eventually_ge_atTop C),
    grows.eventually (eventually_ge_atTop (angularFee (1/β) C))] with N hm hc' hb hk' hz hy
  intro t₀ ht₀ φ A θ s w h hw p r σ j a ha he H₀ hH
  obtain ⟨Λ,hs,hf,-,hh⟩ := hm ht₀ (.inr (.inr rfl)) h hw p ha he
  exact hH.priced hs hf hh h.data.g_positive hc' hz hy hk'.2 hb

theorem segment_third_uniform (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (η ξ : UnitTorusMollifier) (m : Method q.setup) (hprof : m.Profiles) (B J : ℝ)
    (hu : β ≤ 1/100000000) :
    ∀ᶠ N in atTop, ∀ {t₀ : ℝ} (ht₀ : t₀ ∈ Icc (0:ℝ) 1) {ψ : UnitTorusMollifier},
    ψ = η ∨ ψ = ξ ∨ ψ = Critical.TwoLoop.Return.FinitePart.segment η ξ t₀ ht₀ →
    let φ := Critical.TwoLoop.Return.FinitePart.segment η ξ t₀ ht₀
    ∀ {A θ : ℝ} {s : Gauge W φ m B A} {w : Input} (h : s.Room w),
    w ∈ Plate β J A → ∀ p : Fit N A θ,
    let r := s.scheduled p hu (Nat.zero_le _)
    let σ := Tangent.Radii.radius N A θ 0
    let j := s.grid.firstFace (Real.log σ)
    let a := h.contact r.bound r.arc
    let V := Seed.copy W 0
    h.Activation j (Real.exp (-β*A)) → (ν₀).real (h.safe j)ᶜ ≤ Real.exp (-100*A) →
    Contribution (ν₁) a (freeNoise φ V h.data.i h.data.g) (freeNoise ψ V h.data.i h.data.g)
      (switched a ψ V h.data.i h.data.g) (root N^(-204:ℤ)) := by
  obtain ⟨d,k,-,h₀⟩ := segment_third_mesh W η ξ m hprof B J hu
  filter_upwards [h₀,grows.eventually (eventually_ge_atTop (minimum (1/β))),
    grows.eventually (radius_fee k)] with N hm hc hk
  intro t₀ ht₀ ψ hψs φ A θ s w h hw p r σ j a V ha he
  obtain ⟨Λ,hs,hf,hg,hh⟩ := hm ht₀ hψs h hw p ha he
  exact hs.contribution hf hg hh hc h.data.g_positive hk

theorem segment_third_initial (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (η ξ : UnitTorusMollifier) (m : Method q.setup) (hprof : m.Profiles) (B J : ℝ)
    (hu : β ≤ 1/100000000) :
    ∀ᶠ N in atTop, ∀ {t₀ : ℝ} (ht₀ : t₀ ∈ Icc (0:ℝ) 1),
    let φ := Critical.TwoLoop.Return.FinitePart.segment η ξ t₀ ht₀
    ∀ {A θ : ℝ} {s : Gauge W φ m B A} {w : Input} (h : s.Room w),
    w ∈ Plate β J A → ∀ p : Fit N A θ,
    let r := s.scheduled p hu (Nat.zero_le _)
    let σ := Tangent.Radii.radius N A θ 0
    let j := s.grid.firstFace (Real.log σ)
    let a := h.contact r.bound r.arc
    let V := Seed.copy W 0
    let g := h.data.g
    let t := root N
    h.Activation j (Real.exp (-β*A)) → (ν₀).real (h.safe j)ᶜ ≤ Real.exp (-100*A) →
    Price a.S (t^(-204:ℤ)+24*g^4) (assembled (ν₁) a.field (note (switched a φ V h.data.i g))) ∧
    Price a.S (t^(-204:ℤ)+t^(-204:ℤ)+96*shapeCost η ξ*(g^4/t^2))
      (assembled (ν₁) a.field (note (angularSwitch a η ξ V h.data.i g))) := by
  filter_upwards [segment_third_uniform W η ξ m hprof B J hu,
    grows.eventually (eventually_ge_atTop (1600:ℝ)),
    grows.eventually (eventually_ge_atTop (Real.exp 1))] with N hf hx hx'
  intro t₀ ht₀ φ A θ s w h hw p r σ j a V g t ha he
  obtain ⟨hl,hh⟩ := Plate.limits hw s.pos.le
  let ℓ := stretch N A θ (-w.1)
  have ht : a.S = σ^2 := by
    change Real.exp (-(-Real.log σ))^2 = _
    rw [neg_neg,Real.exp_log (p.pos (Nat.zero_le _))]
  have hσ : (h.data.i.ε*ℓ)^2 = a.S := by
    rw [ht,show h.data.i.ε = _ from record_scale h.pos w.2.1]
    unfold ℓ stretch
    rw [mul_div_cancel₀ _ (Real.exp_pos _).ne']
  have hg' := (h.plate_strength hw p).2.1
  have hs : Small t h.data.g ℓ :=
    Tangent.Origin.small p hl hh (by linarith only [hx]) hx' h.data.g_positive
      ((mul_le_mul_of_nonneg_left p.low (sq_nonneg _)).trans ((le_div_iff₀ s.pos).mp hg'))
  have hb := (stretch_ratios h.data.i.positive hs (p.stretch_range hl hh).1 hσ).2
  exact ⟨(hf ht₀ (.inr (.inr rfl)) h hw p ha he).completed (leading_plain φ V h.data.i a h.data.g_positive),
    angular_price (hf ht₀ (.inr (.inl rfl)) h hw p ha he) (hf ht₀ (.inl rfl) h hw p ha he) h.data.g_positive hb⟩

end Room
end Gauge
end Critical.Shield.Method.Vary
end
