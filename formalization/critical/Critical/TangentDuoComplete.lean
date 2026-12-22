import Critical.TangentDuoSafe
import Critical.TangentDuoSpan

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance tangentDuoCompleteFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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
theorem SensorSetup.full_compensated {u : ℝ} (h : SensorSetup W φ m B K u)
    (hcover : RestartCover W φ m B K)
    (hsc : Alarm.Selection.Screens W φ m 2 B (crudePrice m+13))
    (hB : 0 < B) (family : Alarm.Family m)
    (hnorm : Collar.normalized m) (hT : TalentiSharpSobolev4) (hh : 103 < m.H)
    (hδ : q.δ ≤ β) (hβ : β ≤ 1/100000000)
    (hg : ∀ᶠ M in atTop, Nonempty (Gauge W φ m B M)) (hd : DecisionJets W φ m B) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ R in atTop, ∀ᶠ J in atTop,
    ∀ θ M : ℝ, 0 < θ → θ ≤ 1/5000000000 →
    ∃ F : ℝ, 1 ≤ F ∧ ∀ C b₀ f d₀ : ℝ, 1 ≤ C → 0 < b₀ → f ≤ c → F ≤ d₀ →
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
      (e ≠ 0 → p.TerminalStrip (readingVelocity (Tangent.Radii.radius A A θ 0)
          x.2.1 e) (0,e,0) N σ f d₀) →
      (∀ l ∈ Set.Icc (s.grid.firstFace (Real.log (Tangent.Radii.radius N A θ 0)))
          (s.grid.firstFace (-β*A)), ∀ hl : l ≤ s.grid.k,
        ∀ {y : ℝ} (hy : y ∈ s.grid.arc l),
          y ∈ Set.Ico (Real.log (Tangent.Radii.radius N A θ 0)) (-β*A) →
        d.room.self_of_nhds.DuoProbe hl hy (0,e,0) N σ f d₀) ∧
      ∀ l ∈ Set.Ico (s.grid.firstFace (Real.log (Tangent.Radii.radius N A θ 0)))
          (s.grid.firstFace (-β*A)), ∀ hl : l < s.grid.k,
        d.room.self_of_nhds.RawSwitch hl (0,e,0) σ b₀ 0 := by
  obtain ⟨c,hc,he⟩ := h.compensated hcover hsc hB family hnorm hT hh hδ hβ hg hd
  refine ⟨c,hc,?_⟩
  have hc' : 0 ≤ crudePrice m := (by linarith only [abs_nonneg m.badRate] :
    0 ≤ |m.badRate|+12).trans (crudePrice_ge m)
  have ht := tendsto_id.const_mul_atTop (show (0:ℝ) < 2 by norm_num)
  filter_upwards [he,ht.eventually (terminal_safe hc' family hh hB hδ hβ hT h.half hsc)]
    with R he hs
  filter_upwards [he,ht.eventually hs,eventually_ge_atTop (0:ℝ)] with J he hs hJ
  intro θ M hθ ht'
  obtain ⟨F,hF,hpass⟩ := he θ M hθ ht'
  refine ⟨F,hF,?_⟩
  intro C b₀ f d₀ hC hb₀ hf hd₀
  obtain ⟨S,hS⟩ := eventually_atTop.mp (hs.and
    (FlatBoard.terminal_checks W φ m B hnorm (by linarith only [hh])))
  filter_upwards [hpass C b₀ hC hb₀,flat_growth hb₀,eventually_ge_atTop S,
    eventually_ge_atTop (64:ℝ),
    Tangent.Origin.grows.eventually (eventually_ge_atTop (64*(J+40)))]
    with N he hr' hA hN h₂
  intro A σ x s d hsig hline hP hr hg hq b r v L hσ hm hL hl e X H hD hrun D₀ p hstrip
  have hcut : -A/100 < -β*A := by
    linarith only [s.pos,mul_le_mul_of_nonneg_right hβ s.pos.le]
  have hroll : Through (s.rolling A x) P (-A/100) (2*R) := by
    apply (s.through s x le_rfl rfl hcut).mpr
    exact fun i hi t ht₀ ht₁ => hrun i hi t ht₀ (ht₁.trans hcut.le)
  have hw : x.2.1 ≤ 1 := by
    nlinarith only [hq,hN,mul_le_mul_of_nonneg_right hN (sq_nonneg x.2.1)]
  have hs' : Trajectory.Body.Safe β (2*J) A x := by
    have hu : Trajectory.Body.Safe β (2*J) (- -A) x := hP.2.2
    rwa [neg_neg] at hu
  obtain ⟨h₁,h₃⟩ := hS A (hA.trans d.fit.low)
  obtain ⟨hlive,hswap⟩ := he d hsig hline hP hr hg hq (L:=L) (v:=v) hσ hm hL hl hD hroll
  refine d.join_compensated hβ ⟨?_,hswap⟩
    (d.terminal_arc p hβ hσ hm (L:=L) hL (v:=v) hl hJ h₂ hg hw
      (hr' d.fit.low hσ.le) (h₁ d.room.self_of_nhds hs' hrun) h₃ hstrip)
  intro l hl hl' y hy hy'
  obtain ⟨Γ,I,hΓ,n,a,q,hq⟩ := hlive l hl hl' hy hy'
  exact ⟨Γ,I,hΓ,n,a,q,fun z => (hq z).weaken d.fit.positive.le hf hd₀
    (zero_le_one.trans (hF.trans hd₀))⟩

end Board
end Gauge
end Critical.Shield.Method.Vary
