import Critical.AnnulusFreeGradientTerminalCore
import Critical.TangentDuoEnergy

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance freeGradientFinalFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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


open Channel Shot Cubic.Warm
namespace Room

local notation "last" => s.grid.firstFace (-β*A)
local notation "D₁" => Directions ((last)+1)
local notation "π₁" => coord ((last)+1)
local notation "Z₀" => (ℕ → Ω)
local notation "H₀" => UnitTorusL2


open Board Alarm.OffBall
variable [StandardBorelSpace Ω] [Nonempty Ω]

theorem terminal_polynomial (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (m : Method q.setup) (hB : 0 < B) (family : Alarm.Family m)
    (K : ℝ) (hc : Clipping W φ (64*(Spatial.Deep.bump (plateDepth (frozenExponent q m.H K))).val) B)
    (hT : TalentiSharpSobolev4) (hh : 103 < m.H) (hδ : q.δ ≤ β)
    (hβ : β ≤ 1/100000000) (hs : DecisionJets W φ m B)
    (hK : Gauge.sensorWidth W φ m B K ≤ m.C) (hloc : ∀ᶠ u in 𝓝[>] (0:ℝ), m.Localized u 1 K)
    (hu : TerminalMoments W φ m B K) :
    ∀ᶠ R in atTop, ∀ᶠ J in atTop,
      ∀ᶠ A in atTop, ∀ {s : Gauge W φ m B A} {x : State}
        (h : s.Room (-A,x,0)) {l : ℕ} (hl : l ≤ s.grid.k) {t : ℝ} (ht : t ∈ s.grid.arc l),
        t ≤ -β*A → l = s.grid.firstFace t → Trajectory.Body.Safe β J A x → Through (s.sample x) P (-β*A) R →
        h.TerminalPolynomial (h.contact hl ht) l (frozenExponent q m.H K) := by
  obtain ⟨he,_⟩ := Room.joint_inputs W φ m hB family
    (ζ₀:=plateDepth (frozenExponent q m.H K)) hc hT hh hδ hβ
  have hm : 0 < m.C := by
    refine lt_of_lt_of_le ?_ hK
    unfold sensorWidth
    have hh := (frozen_ritz (W:=W) (φ:=φ) (B:=B) q.setup.pos zero_lt_one K).choose_spec.choose_spec.2.1
    exact div_pos (by positivity) hh
  exact terminal_from_charges W φ m hB K hm
    (charged_horizon W φ m hB family K he hT hh hδ hβ hs hK hloc) hu

end Room
end Gauge
end Critical.Shield.Method.Vary
