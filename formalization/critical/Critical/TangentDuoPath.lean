import Critical.TangentDuoComplete
import Critical.TangentDuoNear
import Critical.TransitArcTurnRun

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance tangentDuoTurnFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 1800000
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

/-- Heat windows on a compensated physical trajectory. The global hypotheses on
the sensor list do not involve the particular trajectory or its tangent. -/
theorem SensorSetup.path_probes {u : ℝ} (h : SensorSetup W φ m B K u)
    (hcover : RestartCover W φ m B K)
    (hsc : Alarm.Selection.Screens W φ m 2 B (crudePrice m+13))
    (hB : 0 < B) (family : Alarm.Family m)
    (hnorm : Collar.normalized m) (hT : TalentiSharpSobolev4) (hh : 103 < m.H)
    (hδ : q.δ ≤ β) (hβ : β ≤ 1/100000000)
    (hg : ∀ᶠ M in atTop, Nonempty (Gauge W φ m B M)) (hd : DecisionJets W φ m B) :
    ∃ c : ℝ, 0 < c ∧ c ≤ β/32 ∧ ∀ᶠ R in atTop, ∀ᶠ J in atTop,
    ∀ θ M : ℝ, 0 < θ → θ ≤ 1/5000000000 →
    ∃ F : ℝ, 160 ≤ F ∧ ∀ C f d₀ : ℝ, 1 ≤ C → 0 < f → f ≤ c → F ≤ d₀ →
    ∀ᶠ N in atTop, ∀ {A σ : ℝ} {x : State} {s : Gauge W φ m B A}
      (d : Board s (-A,x,0) N θ M),
      d.DecisionSignals → d.SensorLine → (-A,x,0) ∈ Plate β J A →
      Regime C N θ → 0 < x.2.1 → x.2.1^2 * N ≤ 64 →
      ∀ {b : ℝ → State} {r v : ℝ} {L : Coordinates.Kinetic}, 0 < σ →
      cellMassSpeed A N J σ b r → ‖L‖ ≤ 1 → |σ⁻¹*v| ≤ 800/Real.sqrt N →
      let e := arcDirection b r v (σ • L)
      let X := readingVelocity (Tangent.Radii.radius N A θ 0) x.2.1 e
      let H := duoScale N σ
      (∀ i ≤ Tangent.Radii.count N A θ, d.physicalReadings.D i X ≤ H) →
      Through (s.sample x) P (-β*A) (2*R) →
      ∀ {D₀ : ℝ} (p : FlatBoard d.room.self_of_nhds θ D₀),
      (e ≠ 0 → p.TerminalCells (readingVelocity (Tangent.Radii.radius A A θ 0)
          x.2.1 e) (0,e,0) N σ f d₀ (163850*focusRatio m)) →
      d.room.self_of_nhds.PathProbes e (Tangent.Radii.radius N A θ 0) N σ f d₀ := by
  obtain ⟨c,hc,he⟩ := h.full_compensated hcover hsc hB family hnorm hT hh hδ hβ hg hd
  let D := 163850*focusRatio m
  have hD₀ : 0 < D := by
    have := (focusRatio_ge m).1
    unfold D
    positivity
  have hβ' := q.beta
  refine ⟨min c (min (β/32) (β/128/D)),by positivity,
    (min_le_right _ _).trans (min_le_left _ _),?_⟩
  filter_upwards [he] with R he
  filter_upwards [he,eventually_ge_atTop (0:ℝ)] with J he hJ
  intro θ M hθ hθ'
  obtain ⟨F,_,hF⟩ := he θ M hθ hθ'
  refine ⟨max F 160,le_max_right _ _,?_⟩
  intro C f d₀ hC hf hf' hd₀
  obtain ⟨S,hS⟩ := eventually_atTop.mp
    (FlatBoard.terminal_cells W φ m B hnorm (by linarith only [hh]) hd)
  filter_upwards [hF C f f d₀ hC hf (hf'.trans (min_le_left _ _))
      ((le_max_left _ _).trans hd₀),eventually_ge_atTop S,
    eventually_ge_atTop (64:ℝ),
    Tangent.Origin.grows.eventually (eventually_ge_atTop (64*(J+40)))]
    with N he hA hN h₂
  intro A σ x s d hsig hline hP hr hg hq b r v L hσ hm hL hl e X H hD hrun D₀ p hcells
  have hw : x.2.1 ≤ 1 := by
    nlinarith only [hq,hN,mul_le_mul_of_nonneg_right hN (sq_nonneg x.2.1)]
  have hs : ‖x.2.1‖ ≤ 1 := by rwa [Real.norm_eq_abs,abs_of_pos hg]
  obtain ⟨hH,hv,_,ha⟩ := macro_velocity d.fit p.grid.fit hm hσ hL hl hJ h₂ hg hw
  rw [Gauge.reading_forward (p.grid.fit.pos (Nat.zero_le _)) hg] at hv
  obtain ⟨hp,hq'⟩ := he d hsig hline hP hr hg hq (L:=L) (v:=v) hσ hm hL hl hD hrun p
    (fun h => hS A (hA.trans d.fit.low) p d.fit.positive.le d.fit.low (hσ.le.trans hH)
      hs (hv.trans (mul_le_mul_of_nonneg_left hH (Real.exp_pos _).le))
      ((ha h).trans hH) (hcells h))
  refine ⟨fun n hn hn' _ ht ht' => hp n hn hn'.le ht ht',?_⟩
  intro n hn hn'
  obtain ⟨Γ,I,hΓ,k,a,t,hoff,ht,h₁⟩ := hq' n hn hn'
  have hd' : 0 ≤ d₀ := (by norm_num : (0:ℝ) ≤ 160).trans ((le_max_right _ _).trans hd₀)
  exact ⟨Γ,I,hΓ,k,a,t,hoff,ht.trans (mul_le_mul_of_nonneg_right
    (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hd' s.pos.le)) hσ.le),h₁⟩

end Board
end Gauge
end Critical.Shield.Method.Vary
