import Critical.SpatialTotalPlate
import Critical.MeterSensorJets

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance spatialTotalRealFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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
local instance spatialTotalRealSpace : MeasurableSpace C(UnitTorus, ℝ) := borel _
local instance spatialTotalRealBorel : BorelSpace C(UnitTorus, ℝ) := ⟨rfl⟩

variable {H : Type} [NormedAddCommGroup H] [NormedSpace ℝ H]
  {π : ℕ → H →L[ℝ] RealTorusL2} {θ : ℕ → ℝ} {a : ℕ → ℕ → Ω} {z : ℕ → Ω}
  {D : Operator} {d : H}


variable {h} (l : h.FrozenLeg j z θ a D) (hj : j < s.grid.k)
local notation "τ" => s.grid.t (j+1)
local notation "δ₀" => 10*q.setup.δ
local notation "hd₀" => (mul_pos (by norm_num : (0:ℝ) < 10) q.setup.pos)
local notation "decisionMatrix" => Frozen.fixed (hd₀) q.setup.small


set_option Elab.async false
open Shot Alarm.OffBall

variable [StandardBorelSpace Ω] [Nonempty Ω]
variable {γ θ : ℝ}




theorem physical_plate (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (q : Plan β) (hb : 0 < B) (h₀ : ℝ)
    {b : ℝ} (hb' : 0 < b) (K : ℝ) :
    ∃ L : ℝ, ∀ {m : Method q.setup}, m.H = h₀ → L ≤ m.C →
      (∀ᶠ r in 𝓝[>] (0:ℝ), m.Localized r b K) → Family m →
      ∀ {ζ₀ : Spatial.Deep.Depth}, Clipping W φ (64*ζ₀.val) B →
      TalentiSharpSobolev4 → 103 < m.H → q.δ ≤ β → β ≤ 1/100000000 →
      (∀ᶠ M in atTop, Nonempty (Gauge W φ m B M)) →
      ∀ᶠ R in atTop, ∀ᶠ J in atTop, ∀ {η : ℝ}, 0 < η →
        ∀ᶠ A in atTop, ∀ {s : Gauge W φ m B A} {w : Input} (hw : ∀ᶠ u in 𝓝 w, s.Room u)
          {k : ℕ}, k ≤ s.grid.k → w ∈ Plate β J A → s.grid.logPoint k ≤ -A/100 →
          Through (s.rolling (-w.1) w.2.1) P (s.grid.logPoint k) R →
          ∃ E, MeasurableSet E ∧ (ν₀).real E ≤ Real.exp (-(5*ζ₀.val)*A) ∧
            ∃ hp : RateProbes s K,
            ∀ {H : Type} [NormedAddCommGroup H] [NormedSpace ℝ H]
              (π : ℕ → H →L[ℝ] RealTorusL2), (∀ i, ‖π i‖ ≤ 1) →
            ∀ᵐ z ∂ν₀, z ∉ E → z ∈ hw.self_of_nhds.safe k →
              hw.self_of_nhds.SensorBound π k (Real.exp (η*A)) z hp ∧
              hw.self_of_nhds.EnergyBound π k (Real.exp (η*A)) z := by
  obtain ⟨L,hL⟩ := uniform_plate W φ q hb h₀ hb' K
  refine ⟨L,?_⟩
  intro m hh hm hp hf ζ₀ hc hT hh' hδ hu hg
  filter_upwards [hL hh hm hp hf hc hT hh' hδ hu hg] with R hr
  filter_upwards [hr] with J hJ
  intro η hη
  filter_upwards [hJ hη] with A ha s w hw k hk hx ht hr
  rw [← hw.self_of_nhds.frozenSafe_eq hk]
  exact ha hw hk hx ht (fun {_} d _ hj => d.stage_eq (hj.trans_le hk).le) hr

end Room
end Gauge
end Critical.Shield.Method.Vary
