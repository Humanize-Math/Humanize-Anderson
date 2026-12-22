import Critical.SpatialFourthCalibrate
import Critical.SpatialFourthObserved

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance spatialFourthMeasuredFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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

namespace Room

variable (h : s.Room w)
local instance spatialFourthMeasuredSpace : MeasurableSpace C(UnitTorus, ℝ) := borel _
local instance spatialFourthMeasuredBorel : BorelSpace C(UnitTorus, ℝ) := ⟨rfl⟩

variable {H : Type} [NormedAddCommGroup H] [NormedSpace ℝ H]
  {π : ℕ → H →L[ℝ] RealTorusL2} {θ : ℕ → ℝ} {a : ℕ → ℕ → Ω} {z : ℕ → Ω}
  {D : Operator} {d : H}


variable {h} (l : h.FrozenLeg j z θ a D) (hj : j < s.grid.k)
local notation "τ" => s.grid.t (j+1)
local notation "δ₀" => 10*q.setup.δ
local notation "hd₀" => (mul_pos (by norm_num : (0:ℝ) < 10) q.setup.pos)
local notation "decisionMatrix" => Frozen.fixed (hd₀) q.setup.small


set_option Elab.async false
open Shot

variable [StandardBorelSpace Ω] [Nonempty Ω]
variable {γ θ : ℝ}

theorem measured_sensors (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (q : Plan β) (B : ℝ) {b : ℝ} (hb : 0 < b) (K : ℝ) (hθ : 0 ≤ θ) :
    ∃ L : ℝ, ∀ {m : Method q.setup}, L ≤ m.C → historyExponent m + 22 ≤ θ →
      (∀ᶠ r in 𝓝[>] (0:ℝ), m.Localized r b K) → Family m →
      ∀ {J γ : ℝ} {rates : Contact.Rates}, 0 < γ → ∀ t : ℕ,
        Spatial.ScarceAt W φ m 2 B J (rates.height φ β J) →
        ∀ᶠ A in atTop, ∀ {s : Gauge W φ m B A} {w : Input} (h : s.Room w)
          (v : Gauge W φ m B (-w.1)) {k : ℕ} (_hk : k ≤ s.grid.k), A ≤ -w.1 → ⌊-w.1⌋₊ = ⌊A⌋₊ →
          s.grid.logPoint k < -β*(-w.1) →
          (∀ j < k, ObservedRecord W φ q m 2 B J rates (v.lockedSample w.2.1) j) →
          ∃ E, MeasurableSet E ∧ (ν₀).real E ≤ Real.exp (-6*A) ∧
            ∀ (hp : RateProbes s K) {q₀ : ℝ}, 1 ≤ q₀ →
            ∀ {H : Type} [NormedAddCommGroup H] [NormedSpace ℝ H]
              (π : ℕ → H →L[ℝ] RealTorusL2), (∀ i, ‖π i‖ ≤ 1) →
            ∀ᵐ z ∂ν₀, z ∉ E → h.frozenGood k z → h.ActivePrefix z k t q₀ (Real.exp (-γ*A)) →
              h.SensorBound π k (Real.exp (γ*A)) z hp := by
  obtain ⟨L,hL⟩ := observed_panels W φ q B hb K hθ
  refine ⟨L,?_⟩
  intro m hm ht hp hf J γ rates hg t hc
  filter_upwards [hL hm hp hf (saving_pos hg t) hc,
    sensors (W:=W) (B:=B) φ m K hg ht t] with A ha hu s w h v k hk hl he hw hr
  obtain ⟨E,hE,hp',ha'⟩ := ha h v hk hl he hw hr
  refine ⟨E,hE,hp',?_⟩
  intro hh q₀ hq H _ _ π hπ
  filter_upwards [hu h hl hk hh hq π hπ] with z hz
  exact fun hn hs hi => hz hs hi (ha' z hn)

end Room
end Gauge
end Critical.Shield.Method.Vary
