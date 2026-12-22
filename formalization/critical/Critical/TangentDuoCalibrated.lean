import Critical.TangentDuoActual
import Critical.SpatialRestartExclusion
import Critical.AnnulusRateCertified
import Critical.TransitHeatFarActivation
import Critical.MeterSensorCandidate
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance tangentDuoCalibratedFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 1300000
set_option synthInstance.maxHeartbeats 120000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {β N K B J : ℝ} {q : Plan β} {m : Method q.setup}
  {D : Set ℝ}
local notation "State" => Trajectory.Body
local notation "Input" => ℝ × State × State
open MeanPath
variable {R A M y : ℝ} {w u : Input} {s : Gauge W φ m B A} {j : ℕ}
open Tangent
namespace Gauge
local notation "ν₀" => (Seed.product P : Measure (ℕ → Ω))
local notation "e₀" => torusOperatorMode 1 (0:Grid 4)

open VaryMatrix
open scoped ContinuousMap


open Tangent.Cylindrical


open Channel
open Tangent.Cylindrical.Local
open Tangent.Cylindrical.Local.Lattice
open scoped ScoreNoise
open Tangent.Radii
open Lifts (MatrixData)

variable {θ C : ℝ}


open Trajectory (direction)
namespace Board
variable [StandardBorelSpace Ω] [Nonempty Ω]
variable {x : State} (d : Board s (-A,x,0) N θ M)
local notation "endIndex" => Tangent.Radii.count N A θ
local notation "r₀" => Tangent.Radii.radius N A θ 0
local notation "h₀" => d.room.self_of_nhds
local notation "TangentV" => Tangent.Match.Velocity MatrixData


open Tangent.Match


local notation "rad" => Tangent.Radii.radius N A θ
open TwoLoop.Return.Difference
local notation "table₀" => s.table d.fit d.small d.room
local notation "load₀" => d.physicalReadings
variable {g H c F σ f D₁ : ℝ} {e : State} {X : TangentV} {l : ℕ}


local notation "rtime" => (fun i => Real.log (rad i))
local notation "indices" => (fun i => Mesh.firstFace (Gauge.grid s) (rtime i))
local notation "history" => Room.records (h₀) (r₀)

open Cubic.Warm




open Tangent.Origin
open Cubic.Feed (duoScale)

open Alarm.OffBall Room Even

omit [StandardBorelSpace Ω] [Nonempty Ω] in
/-- The probability and the scalar feedback estimates require only the
physical prefix, without varying the record or attaching a nearby center. -/
theorem SensorSetup.testable {u : ℝ} (h : SensorSetup W φ m B K u)
    (hB : 0 < B) (family : Alarm.Family m)
    (hT : TalentiSharpSobolev4) (hh : 103 < m.H) (hδ : q.δ ≤ β)
    (hβ : β ≤ 1/100000000) (hg : ∀ᶠ M in atTop, Nonempty (Gauge W φ m B M))
    (hsc : Alarm.Selection.Screens W φ m 2 B (crudePrice m+13)) :
    ∀ᶠ R in atTop, ∀ᶠ J in atTop, ∀ᶠ N in atTop,
    ∀ {A θ M : ℝ} {w : Input} {s : Gauge W φ m B A} (d : Board s w N θ M),
      w ∈ Plate β J A → -w.1 ≤ 2*A → Through (s.rolling (-w.1) w.2.1) P (-A/100) (2*R) →
      w.2.1.2.1^2 * N ≤ 64 → d.SafeCost ∧ d.Certified ∧ d.Pulses := by
  have ht := tendsto_id.const_mul_atTop (by norm_num : (0:ℝ) < 2)
  have hc : 0 ≤ crudePrice m := by linarith only [crudePrice_ge m,abs_nonneg m.badRate]
  have hs := ht.eventually <| Gauge.arbitrary_safe hc family hh hB hδ hβ hT hg h.half hsc
  have hp := ht.eventually <| late_activation_sharp W φ m hB family hT hh hδ hβ hg
  filter_upwards [Reset.availability W φ m hB family h.base hT hh hδ hβ hg,
    Shot.feedback_uniform W φ m hB family h.full hT hh hδ hβ hg,
    eventually_ge_atTop (0:ℝ),hs,hp] with R he hf hr hsafe hpulse
  filter_upwards [he,hf,hsafe,hpulse] with J he hf hsafe hpulse
  obtain ⟨R₀,hR,hv⟩ := he
  obtain ⟨U,hU⟩ := eventually_atTop.mp <| (hf R₀ hR hv).and
    ((Room.calibration_budget W φ m B).and (hsafe.and hpulse))
  filter_upwards [small_cutoff W φ m B,eventually_ge_atTop U,eventually_ge_atTop (2560*R)]
    with N he hn hl
  intro A θ M w s d hw hL hthrough hq
  obtain ⟨hfb,hcost,hs,hp⟩ := hU A (hn.trans d.fit.low)
  have hsafe : d.SafeCost := fun _ hi => hs d.room hw hthrough
    (s.scheduled d.fit d.small hi) (d.radius_upper hi)
  refine ⟨hsafe,?_,?_⟩
  · intro k hk
    let p := s.scheduled d.fit d.small hk
    let h := d.room.self_of_nhds
    have hy := d.radius_upper hk
    have hb := hcost h (he d hw) _ p.bound (hsafe _ hk)
    have hcap := p.scalar_cap h hw.1 hr hl hq (zero_lt_one.trans d.fit.positive) hthrough hy
    have ht' : (h.contact p.bound p.arc).S ≤ 1 :=
      under (hy.trans (by linarith only [s.pos]))
    have hD := p.calibrated h ht' le_rfl hcap (hfb p h hw hy hthrough d.room (he d hw)) hb
    refine ⟨p.denominator_eq h ?_,hD⟩
    exact ((h.annular_weight (d.fit.positive.le.trans d.fit.low)).trans hD.1).trans
      (neg_le_abs _)
  intro k hk l hl i
  let p := s.scheduled d.fit d.small hk
  let h := d.room.self_of_nhds
  have hy := d.radius_upper hk
  have hu : s.BeforeShot w (Real.log (Tangent.Radii.radius N A θ k)) (2*R) :=
    fun j hj t h ht => (s.ratio_le w j t _).mpr (hthrough j hj t h (ht.le.trans hy))
  have hs' := hy.trans (show -A/100 ≤ -β*(-w.1) by
    linarith only [mul_le_mul_of_nonneg_left hL q.beta.le,mul_le_mul_of_nonneg_right hβ s.pos.le,s.pos])
  exact (hp s p h hw hu d.room (h.before_cells hs') l hl i).trans
    (Real.exp_le_exp.mpr (by linarith only [hy,s.pos]))
end Board
end Gauge
end Critical.Shield.Method.Vary
