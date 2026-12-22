import Critical.AnnulusFreeCrudeModel
import Critical.AnnulusFreeTrialGood

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance trialMomentSumsFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 520000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {β N K B J : ℝ} {q : Plan β} {m : Method q.setup}
  {D : Set ℝ}
local notation "State" => Trajectory.Body
local notation "Input" => ℝ × State × State
open MeanPath
variable {L R A M y : ℝ} {w u : Input} {s : Gauge W φ m B A} {j : ℕ}
open Tangent
namespace Gauge
local notation "ν₀" => (Seed.product P : Measure (ℕ → Ω))
local notation "e₀" => torusOperatorMode 1 (0:Grid 4)

open VaryMatrix
open scoped ContinuousMap

open Tangent.Cylindrical


open Channel Local Lattice FreeSum Even Metric Shot Room
open Tangent.Radii
open Lifts (MatrixData)
local notation "Atom" => UnitTorus × UnitTorus
local notation "Column" => Tangent.Match.Velocity MatrixData
variable [StandardBorelSpace Ω] [Nonempty Ω]
variable {i : ℕ} {θ H D₀ κ δ : ℝ} {E : Set (ℕ → Ω)}

namespace Room
open Board Alarm.OffBall

theorem trial_sums {u : ℝ} (g : SensorSetup W φ m B K u)
    (hB : 0 < B) (family : Alarm.Family m)
    (hT : TalentiSharpSobolev4) (hh : 103 < m.H) (hδ : q.δ ≤ β)
    (hβ : β ≤ 1/100000000) (hgauge : ∀ᶠ M in atTop, Nonempty (Gauge W φ m B M)) :
    ∀ᶠ R in atTop, ∀ᶠ J in atTop, ∀ {δ : ℝ}, 0 < δ →
    ∀ᶠ N : ℝ in atTop, ∀ {A θ M : ℝ} {s : Gauge W φ m B A} {w : Input}
      (d : Gauge.Board s w N θ M),
      w ∈ Plate β J A → 0 < w.2.1.2.1 → Through (s.rolling (-w.1) w.2.1) P (-A/100) (2*R) →
      (∀ {i : ℕ} (hi : i ≤ Tangent.Radii.count N A θ) (X : Column) {H : ℝ},
        d.CrudeSlices hi X (δ/3) H → d.CrudeJump K hi X δ H) := by
  filter_upwards [trial_good g hB family hT hh hδ hβ hgauge] with R hR
  filter_upwards [hR] with J hJ
  intro δ hp
  obtain ⟨κ,hk,hj⟩ := hJ (show 0 < δ/3 by positivity)
  have he : Tendsto (fun N => Real.exp (Real.log N/100)) atTop atTop :=
    Real.tendsto_exp_atTop.comp (Real.tendsto_log_atTop.atTop_div_const (by norm_num))
  obtain ⟨T,ht⟩ := eventually_atTop.mp (hj.and ((history_packing κ hp).and
    (he.eventually (eventually_ge_atTop (2*φ.radius)))))
  filter_upwards [eventually_ge_atTop T,eventually_ge_atTop (100:ℝ)] with N hT hN A θ M s w d hw hg hrun
  let h := d.room.self_of_nhds
  have hga : 1 ≤ w.2.1.2.1*A := by rw [mul_comm]; exact d.origin_lower hw
  intro i hi X H hu
  obtain ⟨hj,hc,hφ⟩ := ht N hT
  have hr := d.fit.pos hi
  have hv := (d.exposure_radius hw hi hN hφ).2.2.1
  obtain ⟨E,hE,hE',h₁⟩ := hj d.fit.low d.fit.high d.room (s.scheduled d.fit d.small hi)
    (d.radius_upper hi) hw hg hga hrun (by rwa [Real.exp_log hr])
  rw [Real.exp_log hr] at h₁
  exact ⟨E,hE,hE',d.crude_steps hi X hg hk hc hE h₁ hu.1 hu.2⟩

end Room
end Gauge
end Critical.Shield.Method.Vary
