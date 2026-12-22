import Critical.TangentDuoProbes
import Critical.TangentDuoPrevious
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance tangentDuoActualFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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
/-- Uniform loss for the compensation on each adjacent pair of physical grid cells. -/
theorem flat_actual (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (q : Plan β) (hB : 0 < B) (h : ℝ) (K : ℝ) :
    let L := max (frozen_window W φ q.setup.pos B zero_lt_one K
      (add_nonneg (le_max_left 0 (frozenExponent q h K)) (by norm_num : (0:ℝ) ≤ 26))).choose
      ((4*(max 0 (sensor_exponent q h)+56)+4)/
        (frozen_ritz (W:=W) (φ:=φ) (B:=B) q.setup.pos zero_lt_one K).choose_spec.choose)
    ∀ {m : Method q.setup}, m.H = h → L ≤ m.C →
    (∀ᶠ r in 𝓝[>] (0:ℝ), m.Localized r 1 K) → Alarm.Family m →
    OffBall.Clipping W φ (64*(plateDepth (frozenExponent q h K)).val) B →
    TalentiSharpSobolev4 → 103 < m.H →
    q.δ ≤ β → β ≤ 1/100000000 → (∀ᶠ M in atTop, Nonempty (Gauge W φ m B M)) →
    Collar.normalized m → DecisionJets W φ m B →
    ∃ c : ℝ, 0 < c ∧ ∀ {θ : ℝ}, 0 < θ → θ ≤ 1/5000000000 →
    ∀ M : ℝ, ∃ F : ℝ, 1 ≤ F ∧ ∀ᶠ R in atTop, ∀ᶠ J in atTop,
    ∀ {χ : ℝ}, 0 < χ → ∀ (r₂ D f n n₁ r₁ : ℕ), 1 ≤ f → 2 ≤ θ*r₁ →
    f+2+2*(4*n)+3 ≤ D → pdepth θ (f+2+2*(4*n)) ≤ r₂ →
    ∀ C b₀ : ℝ, 1 ≤ C → 0 < b₀ →
    ∀ᶠ N in atTop, ∀ {A σ : ℝ} {x : State} {s : Gauge W φ m B A}
      (d : Board s (-A,x,0) N θ M),
      d.DecisionSignals → (-A,x,0) ∈ Plate β J A → d.SafeCost → d.Certified → d.Pulses →
      Regime C N θ → 0 < x.2.1 → ‖x.2.1‖ ≤ 1 →
      (∀ i ≤ Tangent.Radii.count N A θ, d.PulseSlope i (frozenExponent q m.H K)) →
      ∀ {b : ℝ → State} {r v : ℝ} {L : Coordinates.Kinetic}, 0 < σ →
      cellMassSpeed A N J σ b r → ‖L‖ ≤ 1 → |σ⁻¹*v| ≤ 800/Real.sqrt N →
      let e := arcDirection b r v (σ • L)
      let X := readingVelocity (Tangent.Radii.radius N A θ 0) x.2.1 e
      let H := duoScale N σ
      (∀ i ≤ Tangent.Radii.count N A θ, d.physicalReadings.D i X ≤ H) →
      Through (s.rolling A x) P (-A/100) (2*R) →
      d.Sound n₁ r₁ → d.ArcPrices (2*historyExponent m+60) →
      (∀ j, ∀ hj : j < Tangent.Radii.count N A θ, ∃ (E : Set (ℕ → Ω)) (u : ℝ),
        24 ≤ u ∧ d.FrozenSurvey (j+1) f n u χ (frozenExponent q h K+1) E ∧
        d.Relaxed hj X r₂ D f n u H χ E) →
      (∀ l ∈ Set.Icc (s.grid.firstFace (Real.log (Tangent.Radii.radius N A θ 0)))
          (s.grid.firstFace (-A/100)), ∀ hl : l ≤ s.grid.k,
        ∀ {y : ℝ} (hy : y ∈ s.grid.arc l),
          y ∈ Set.Icc (Real.log (Tangent.Radii.radius N A θ 0)) (-A/100) →
        d.room.self_of_nhds.DuoProbe hl hy (0,e,0) N σ c F) ∧
      ∀ l ∈ Set.Ico (s.grid.firstFace (Real.log (Tangent.Radii.radius N A θ 0)))
          (s.grid.firstFace (-A/100)), ∀ hl : l < s.grid.k,
        d.room.self_of_nhds.RawSwitch hl (0,e,0) σ b₀ 0 := by
  intro L m hm hw hloc family h₄ hT hh hδ hβ hg hnorm hd
  have hp := flat_previous W φ q hB h zero_lt_one K hm hw hloc family h₄ hT hh hδ hβ hg
  obtain ⟨c,hc,hc'⟩ := compensated W φ m hB family.profiles hnorm K hloc hh hd hβ
  refine ⟨c,hc,?_⟩
  intro θ hθ ht M
  obtain ⟨F,hF,hpass⟩ := hc' hθ ht M
  refine ⟨F,hF,?_⟩
  filter_upwards [hp] with R hp'
  filter_upwards [hp',eventually_ge_atTop (0:ℝ)] with J hp'' hJ
  intro χ hχ r D f n n₁ r₁ hf hθ' hD hr C b₀ hC hb
  filter_upwards [hp'' hχ r D f n (2*n₁*r₁+1) hf θ M (show (0:ℝ) < 1/32000 by norm_num) hD hr,
    flat_strip W φ m hB family.profiles hnorm hh n₁ r₁ M hθ',
    hpass J C b₀ hJ hC hb,
    Tangent.Origin.grows.eventually (eventually_ge_atTop (64*(J+40)))] with N hp₀ h₀' h₁ h₂
  intro A σ x s d hsig hP hs hc hp hr hg hw hsl b t v L hσ hm hL hl e X H hD hS hn hE hrel
  obtain ⟨hH,hv,hx⟩ := d.compensate_arc hσ hm hL hl hJ h₂
  have hX : d.FlatScale X H := d.flat_velocity hg (hσ.le.trans hH) (hv.trans
    (mul_le_mul (Real.exp_le_exp.mpr (by linarith only [s.pos])) hH hσ.le
      (Real.exp_pos _).le)) hx hD
  have hprev : d.FlatViews X H (2*n₁*r₁+1) := by
    intro j hj l hℓ i hi hi'
    obtain ⟨E,u,hu,hrep,hy⟩ := hrel j hj
    rw [show A/32000 = 1/32000*A by ring]
    exact hp₀ d hP (by simpa only [neg_neg] using hS) hs hc hw hr hX hj hu hrep
      (fun h => (hd h (s.scheduled d.fit d.small hj).bound).1) hy l hℓ i hi hi'
  exact h₁ d hsig hP hs hc hp hr hg hw hsl (L:=L) (v:=v) hσ hm hL hl hD
    (h₀' d hsig hs hc hP hr hw hn hE hX hprev)
end Board
end Gauge
end Critical.Shield.Method.Vary
