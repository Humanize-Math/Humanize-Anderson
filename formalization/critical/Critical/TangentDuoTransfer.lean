import Critical.TangentDuoMove
import Critical.SpatialRestartMacroEighth
import Critical.SpatialRestartMacroVelocity

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance duoTransferFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 1050000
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



variable {h : s.Room w} {D₀ : ℝ}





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


theorem SensorLine.common (hl : d.SensorLine) (hs : d.DecisionSignals) :
    FlatBoard.CommonDecision (h₀) := by
  refine ⟨?_,fun i hi => (hl.contact i hi).symm,fun i hi => hs.mask hi,
    fun i hi => hs.vector hi,hl.rate⟩
  intro v i hi z
  change (h₀).velocity v z ((h₀).initialJet v s.surface z) i =
    (h₀).frozenVelocity v z ((h₀).initialJet v s.surface z) i
  induction i with
  | zero => rfl
  | succ i ih =>
    rw [Room.velocity,Room.frozenVelocity]
    rw [ih (Nat.le_of_succ_le hi),hl.rate i hi]

theorem SensorSetup.short_path {u : ℝ} (h : SensorSetup W φ m B K u)
    (hcover : RestartCover W φ m B K) (hwidth : frozenWidth W φ m B zero_lt_one K ≤ m.C)
    (hsc : Alarm.Selection.Screens W φ m 2 B (crudePrice m+13))
    (hB : 0 < B) (family : Alarm.Family m)
    (hnorm : Collar.normalized m) (hT : TalentiSharpSobolev4) (hh : 103 < m.H)
    (hδ : q.δ ≤ β) (hβ : β ≤ 1/100000000)
    (hg : ∀ᶠ M in atTop, Nonempty (Gauge W φ m B M)) (hd : DecisionJets W φ m B) :
    ∃ c : ℝ, 0 < c ∧ c ≤ β/32 ∧ ∀ᶠ R in atTop, ∀ᶠ J in atTop,
    ∃ d₂ : ℝ, 32 ≤ d₂ ∧ ∀ (d₁ : ℕ), d₂ ≤ d₁ →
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
      |D₀| ≤ A → (let Y := readingVelocity (Tangent.Radii.radius A A θ 0) x.2.1 e
       e ≠ 0 → p.ShortRows Y N H d₁) →
      d.room.self_of_nhds.PathProbes e (Tangent.Radii.radius N A θ 0) N σ f d₀ := by
  obtain ⟨ε,c,hε,hc,hc',hfirst⟩ :=
    h.pulse_path hcover hsc hB family hnorm hT hh hδ hβ hg hd
  refine ⟨c,hc,hc',?_⟩
  have hc₀ : Alarm.OffBall.Clipping W φ (cloudRate m+10) B := by
    obtain ⟨T,ht⟩ := h.deep
    refine ⟨max T 0, fun i hT hi => ?_⟩
    refine (ht i ((le_max_left _ _).trans hT) hi).trans (Real.exp_le_exp.mpr ?_)
    apply mul_le_mul_of_nonneg_right _ ((le_max_right _ _).trans hT)
    unfold cloudRate
    linarith only [crudePrice_history m,historyExponent_nonneg m]
  have h₈ := FlatBoard.terminal_eighth W φ m hB family hc₀ hT hh hδ hβ hg hwidth h.localized hd
  filter_upwards [hfirst,h₈,h.roll_price hsc hB family hnorm hT hh hδ hβ hg hd] with R hf he hm
  filter_upwards [hf,he,hm,eventually_ge_atTop (0:ℝ)] with J hf he hm hJ
  obtain ⟨d₂,hd₂,he⟩ := he
  refine ⟨d₂,hd₂,?_⟩
  intro d₁ hd₁ θ M hθ hθ'
  obtain ⟨F,hF,hf⟩ := hf θ M hθ hθ'
  refine ⟨F,hF,?_⟩
  intro C f d₀ hC hpf hfc hfd
  obtain ⟨A₀,h₀'⟩ := eventually_atTop.1 ((he (D:=d₁) hd₁ ε).and
    (FlatBoard.terminal_size W φ m B hnorm (by linarith only [hh])))
  filter_upwards [hf C f d₀ hC hpf hfc hfd,FlatBoard.ready_depths d₁ 0 hε,
    hm d₁ hε,(Real.tendsto_log_atTop.const_mul_atTop hθ).eventually (eventually_ge_atTop 1),
    eventually_ge_atTop A₀,eventually_ge_atTop (64:ℝ),
    Tangent.Origin.grows.eventually (eventually_ge_atTop (64*(J+40)))]
    with N hn hready hbill hθA hA hN h₂
  intro A σ x s d hsig hline hP hr hg hq b r v L hσ hm hL hl e X H hD hrun D₀ p hD₀ hprice
  refine hn d hsig hline hP hr hg hq (L:=L) (v:=v) hσ hm hL hl hD hrun p ?_
  intro Y a hne
  have hw : x.2.1 ≤ 1 := by
    nlinarith only [hq,hN,mul_le_mul_of_nonneg_right hN (sq_nonneg x.2.1)]
  have hs : Trajectory.Body.Safe β (2*J) A x := by
    have hu : Trajectory.Body.Safe β (2*J) (- -A) x := hP.2.2
    rwa [neg_neg] at hu
  obtain ⟨h₁,h₃⟩ := h₀' A (hA.trans d.fit.low)
  obtain ⟨hH,hv,_,ha⟩ := macro_velocity d.fit p.grid.fit hm hσ hL hl hJ h₂ hg hw
  have hfwd : forward (Tangent.Radii.radius A A θ 0) x.2.1 Y = (0,e,0) :=
    Gauge.reading_forward (p.grid.fit.pos (Nat.zero_le _)) hg e
  change ‖forward (Tangent.Radii.radius A A θ 0) x.2.1 Y‖ ≤ _ at hv
  rw [hfwd] at hv
  have hs₀ : ‖x.2.1‖ ≤ 1 := by rwa [Real.norm_eq_abs,abs_of_pos hg]
  have hsz := h₃ p (hσ.le.trans hH) hs₀
    (hv.trans (mul_le_mul_of_nonneg_left hH (Real.exp_pos _).le)) (X:=Y) ((ha hne).trans hH)
  obtain ⟨hlog,hbig,_⟩ := hready d.fit.low
  have hqA : x.2.1^2 * A ≤ 128 := by
    linarith only [hq,mul_le_mul_of_nonneg_left d.fit.high (sq_nonneg x.2.1)]
  have heθ : 1 ≤ θ*Real.log A := hθA.trans (mul_le_mul_of_nonneg_left
    (Real.log_le_log (by linarith only [hN]) d.fit.low) hθ.le)
  have hvY : ‖forward (Tangent.Radii.radius A A θ 0) x.2.1 Y‖ ≤ Real.exp (7*A)*H :=
    by rw [hfwd]; exact hv.trans (mul_le_mul_of_nonneg_left hH (Real.exp_pos _).le)
  have hmv := hbill d.fit.low d.fit.high p hP hqA hrun heθ hD₀
    (hσ.le.trans hH) hvY ((ha hne).trans hH) hfwd
  refine FlatBoard.ShortRows.pulsed (hprice hne) (hθ'.trans (by norm_num))
    (hd₂.trans hd₁) hlog hbig (hσ.le.trans hH) hfwd
    (FlatBoard.reach_below (by linarith only [hN]) d.fit.low) hmv ?_
  intro a' i t ht hi h₅ l h₆ hl ht' pt _
  exact h₁ p hs hrun (SensorLine.common d hline hsig) h₆ hl ht' ht.1
    d.fit.positive.le d.fit.low (hσ.le.trans hH) hi (hsz i) h₅ pt

end Board
end Gauge
end Critical.Shield.Method.Vary

