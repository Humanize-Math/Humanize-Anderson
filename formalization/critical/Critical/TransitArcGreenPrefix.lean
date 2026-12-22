import Critical.TangentDuoRouteJump
import Critical.SpatialRestartGreenLive
import Critical.TransitArcGreenRows
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance transitArcGreenPrefixFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 690000
set_option synthInstance.maxHeartbeats 120000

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
variable (d : Board s w N θ M)
local notation "endIndex" => Tangent.Radii.count N A θ
local notation "r₀" => Tangent.Radii.radius N A θ 0
local notation "h₀" => d.room.self_of_nhds
local notation "TangentV" => Tangent.Match.Velocity MatrixData


open Tangent.Match


local notation "rad" => Tangent.Radii.radius N A θ
open TwoLoop.Return.Difference
local notation "table₀" => s.table d.fit d.small d.room
local notation "load₀" => d.physicalReadings
variable {g H : ℝ} {X : TangentV}


open scoped ENNReal



local notation "Op" => UnitTorusOperator
local notation "PT" => UnitTorus × UnitTorus



open Even
variable {κ : ℝ}

omit [StandardBorelSpace Ω] [Nonempty Ω] in
theorem green_radii (hf : Fit N A θ) (hr : Regime C N θ)
    (ht : θ ≤ 1/5000000000) (hj : j < endIndex) :
    2*rad j ≤ rad (j+1) ∧ (rad (j+1))^2/(rad j)^2 ≤ N^(1/10000:ℝ) := by
  obtain ⟨hl,_,hu⟩ := hr.bounds hf hj
  have hp := hf.pos hj.le
  have hq := hf.pos (show j+1 ≤ endIndex from hj)
  have hn := hf.positive.le
  constructor
  · exact (le_div_iff₀ hp).mp ((by norm_num : (2:ℝ) ≤ 16).trans hl)
  rw [← div_pow]
  refine (pow_le_pow_left₀ (div_nonneg hq.le hp.le) hu 2).trans ?_
  rw [← pow_mul,← Real.rpow_mul_natCast (zero_le_one.trans hn)]
  apply Real.rpow_le_rpow_of_exponent_le hn
  norm_num
  linarith only [ht]

open Cubic.Feed (duoScale)
open Tangent.Origin
open Room
theorem SensorSetup.flat_green {u : ℝ} (h : SensorSetup W φ m B K u)
    (hsc : Alarm.Selection.Screens W φ m 2 B (crudePrice m+13))
    (hB : 0 < B) (family : Alarm.Family m)
    (hnorm : Collar.normalized m) (hT : TalentiSharpSobolev4) (hh : 103 < m.H)
    (hδ : q.δ ≤ β) (hβ : β ≤ 1/100000000)
    (hg : ∀ᶠ M in atTop, Nonempty (Gauge W φ m B M)) :
    ∀ᶠ R in atTop, ∀ᶠ J in atTop, ∀ θ M : ℝ, 0 < θ → θ ≤ 1/5000000000 →
    ∀ᶠ N in atTop, ∀ {A C σ : ℝ} {x : State} {s : Gauge W φ m B A}
      (d : Board s (-A,x,0) N θ M),
      (-A,x,0) ∈ Plate β J A →
      Regime C N θ → 0 < x.2.1 → x.2.1^2 * N ≤ 64 →
      ∀ {b : ℝ → State} {r v : ℝ} {L : Coordinates.Kinetic}, 0 < σ →
      cellMassSpeed A N J σ b r → ‖L‖ ≤ 1 → |σ⁻¹*v| ≤ 800/Real.sqrt N →
      let e := arcDirection b r v (σ • L)
      let X := readingVelocity (Tangent.Radii.radius N A θ 0) x.2.1 e
      let H := duoScale N σ
      (∀ i ≤ Tangent.Radii.count N A θ, d.physicalReadings.D i X ≤ H) →
      Through (s.rolling A x) P (-A/100) (2*R) →
      ∀ i, ∀ hi : i < Tangent.Radii.count N A θ, d.GreenObserved X i H → ∀ y : PT,
        eLpNorm (d.transferError hi X y) 128 (d.pointLaw (i+1)) ≤
          ENNReal.ofReal (reserve N H) := by
  have hn := historyExponent_nonneg m
  have hc : 0 ≤ frozenExponent q m.H K+1 := by linarith only [slot_exponent m K]
  have hu : 0 ≤ u := by linarith only [h.large,hn]
  have hcost : 0 ≤ 2*historyExponent m+60 := by linarith only [hn]
  have hp := green_live W φ m hB family hc hu h.motion h.restart hT hh hδ hβ hg hcost
  have hs := h.testable hB family hT hh hδ hβ hg hsc
  have hv := flat_128 W φ m B hnorm (by linarith only [hh])
  filter_upwards [hp,hs] with R hp hs
  filter_upwards [hp,hs,eventually_ge_atTop (0:ℝ)] with J hp hs hJ
  intro θ M hθ ht
  filter_upwards [hp, hs, hv, eventually_ge_atTop (64:ℝ),
    Tangent.Origin.grows.eventually (eventually_ge_atTop (64*(J+40)))]
    with N hp hs hv hN h₂
  intro A C σ x s d hP hr hg hq b t v L hσ hm hL hl e X H hD hS
  have hL₀ : -(-A,x,(0:State)).1 ≤ 2*A := by dsimp;linarith only [s.pos]
  have hS' : Through (s.rolling (-(-A)) x) P (-A/100) (2*R) := by rwa [neg_neg]
  obtain ⟨hs,_,_⟩ := hs d hP hL₀ hS' hq
  have hw : ‖x.2.1‖ ≤ 1 := by
    rw [Real.norm_eq_abs,abs_of_pos hg]
    nlinarith only [hq,hN,mul_le_mul_of_nonneg_right hN (sq_nonneg x.2.1)]
  obtain ⟨hH,hv',hx⟩ := d.compensate_arc hσ hm hL hl hJ h₂
  have hX : d.FlatScale X H := d.flat_velocity hg (hσ.le.trans hH) (hv'.trans
    (mul_le_mul (Real.exp_le_exp.mpr (by linarith only [s.pos])) hH hσ.le
      (Real.exp_pos _).le)) hx hD
  have hA : A/2 ≤ -(-A,x,(0:State)).1 := by dsimp;linarith only [s.pos]
  have hscale := hv d hs hA hw hX
  intro i hi ho
  obtain ⟨hl',hu'⟩ := green_radii d.fit hr ht hi
  exact hp d hP hS' hr (hσ.le.trans hH) hi hl' hu' hscale ho

end Board
end Gauge
end Critical.Shield.Method.Vary
