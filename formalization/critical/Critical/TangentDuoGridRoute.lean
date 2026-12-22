import Critical.TangentDuoGridTest
import Critical.SpatialRestartSlabEighth

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance duoRouteFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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


/-- Only discrete point bounds enter at the two arrays of radii. -/
theorem SensorSetup.discrete_path {u : ℝ} (h : SensorSetup W φ m B K u)
    (hcover : RestartCover W φ m B K) (hwidth : frozenWidth W φ m B zero_lt_one K ≤ m.C)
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
      |D₀| ≤ A → (let Y := readingVelocity (Tangent.Radii.radius A A θ 0) x.2.1 e
       ∀ i ≤ p.grid.part.count, p.terminalRows.D i Y ≤ H) →
      d.room.self_of_nhds.PathProbes e (Tangent.Radii.radius N A θ 0) N σ f d₀ := by
  obtain ⟨ε,c,hε,hc,hc',hfirst⟩ :=
    h.grid_pulse hcover hsc hB family hnorm hT hh hδ hβ hg hd
  refine ⟨c,hc,hc',?_⟩
  have hc₀ : Alarm.OffBall.Clipping W φ (cloudRate m+10) B := by
    obtain ⟨T,ht⟩ := h.deep
    refine ⟨max T 0, fun i hT hi => ?_⟩
    refine (ht i ((le_max_left _ _).trans hT) hi).trans (Real.exp_le_exp.mpr ?_)
    apply mul_le_mul_of_nonneg_right _ ((le_max_right _ _).trans hT)
    unfold cloudRate
    linarith only [crudePrice_history m,historyExponent_nonneg m]
  have h₈ := FlatBoard.grid_eighth W φ m hB family hc₀ hT hh hδ hβ hg hwidth h.localized hd
  filter_upwards [hfirst,h₈,h.roll_price hsc hB family hnorm hT hh hδ hβ hg hd] with R hf he hm
  filter_upwards [hf,he,hm,eventually_ge_atTop (0:ℝ)] with J hf he hm hJ
  obtain ⟨d₂,_,he⟩ := he
  let d₁ := ⌈max d₂ 33⌉₊
  have hd₁ : d₂ ≤ (d₁:ℝ) := (le_max_left _ _).trans (Nat.le_ceil _)
  have hd₃ : 33 ≤ (d₁:ℝ) := (le_max_right _ _).trans (Nat.le_ceil _)
  intro θ M hθ hθ'
  obtain ⟨F,hF,hf⟩ := hf θ M hθ hθ'
  refine ⟨F,hF,?_⟩
  intro C f d₀ hC hpf hfc hfd
  obtain ⟨A₀,h₀'⟩ := eventually_atTop.1 ((he (D:=d₁) hd₁ ε).and
    (FlatBoard.terminal_size W φ m B hnorm (by linarith only [hh])))
  filter_upwards [hf C f d₀ hC hpf hfc hfd,FlatBoard.ready_depths d₁ 0 hε,
    hm d₁ hε,(Real.tendsto_log_atTop.const_mul_atTop hθ).eventually (eventually_ge_atTop 1),
    Real.tendsto_log_atTop.eventually (eventually_ge_atTop 10000000000),
    eventually_ge_atTop A₀,eventually_ge_atTop (64:ℝ),
    Tangent.Origin.grows.eventually (eventually_ge_atTop (64*(J+40)))]
    with N hn hready hbill hθA hlarge hA hN h₂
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
  obtain ⟨_,hbig,_⟩ := hready d.fit.low
  have hqA : x.2.1^2 * A ≤ 128 := by
    linarith only [hq,mul_le_mul_of_nonneg_left d.fit.high (sq_nonneg x.2.1)]
  have heθ : 1 ≤ θ*Real.log A := hθA.trans (mul_le_mul_of_nonneg_left
    (Real.log_le_log (by linarith only [hN]) d.fit.low) hθ.le)
  have hvY : ‖forward (Tangent.Radii.radius A A θ 0) x.2.1 Y‖ ≤ Real.exp (7*A)*H :=
    by rw [hfwd]; exact hv.trans (mul_le_mul_of_nonneg_left hH (Real.exp_pos _).le)
  have hmv := hbill d.fit.low d.fit.high p hP hqA hrun heθ hD₀
    (hσ.le.trans hH) hvY ((ha hne).trans hH) hfwd
  have hlog := hlarge.trans (Real.log_le_log (zero_lt_one.trans d.fit.positive) d.fit.low)
  refine FlatBoard.grid_pulsed (b:=p) (X:=Y) hprice hθ' hd₃ hlog hbig
    (hσ.le.trans hH) hfwd d.fit.positive.le hmv ?_
  intro a' i t ht hi h₅ l h₆ hl ht' pt _
  exact h₁ p hs hrun hθ' (SensorLine.common d hline hsig) h₆ hl ht' ht.1
    d.fit.positive.le d.fit.low (hσ.le.trans hH) hi (hsz i) h₅ pt


/-- The enlarged direction is used only on the boundary of the simultaneous point estimate. -/
theorem SensorSetup.grid_path {u : ℝ} (h : SensorSetup W φ m B K u)
    (hcover : RestartCover W φ m B K) (hwidth : frozenWidth W φ m B zero_lt_one K ≤ m.C)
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
      Through (s.sample x) P (-β*A) (2*R) →
      ∀ {D₀ : ℝ} (p : FlatBoard d.room.self_of_nhds θ D₀), |D₀| ≤ A →
      let Y := readingVelocity (Tangent.Radii.radius A A θ 0) x.2.1 e
      let S := N^(1/50:ℝ)
      let early := fun a => ∀ i ≤ Tangent.Radii.count N A θ, d.physicalReadings.D i X ≤ S*a
      let late := fun a => ∀ i ≤ p.grid.part.count, p.terminalRows.D i Y ≤ S*a
      (∀ a > σ, early a → late a →
        d.room.self_of_nhds.PathProbes e (Tangent.Radii.radius N A θ 0) N a f d₀ →
        ∃ p₁ p₂ : Tangent.Budget, p₁.J = Tangent.Radii.count N A θ ∧ p₂.J = p.grid.part.count ∧
          d.physicalReadings.Axis p₁ X (S*a) ∧ p.terminalRows.Axis p₂ Y (S*a)) →
      d.room.self_of_nhds.PathProbes e (Tangent.Radii.radius N A θ 0) N σ f d₀ ∧
        early σ ∧ late σ := by
  obtain ⟨c,hc,hc',hf⟩ := h.discrete_path hcover hwidth hsc hB family hnorm hT hh hδ hβ hg hd
  refine ⟨c,hc,hc',?_⟩
  filter_upwards [hf] with R hf
  filter_upwards [hf] with J hf
  intro θ M hθ hθ'
  obtain ⟨F,hF,hf⟩ := hf θ M hθ hθ'
  refine ⟨F,hF,?_⟩
  intro C f d₀ hC hpf hfc hfd
  filter_upwards [hf C f d₀ hC hpf hfc hfd] with N hf
  intro A σ x s d hsig hline hP hr hg hq b r v L hσ hm hL hl e X hrun D₀ p hD₀ Y S early late hₐ
  let Q := fun a => d.room.self_of_nhds.PathProbes e (Tangent.Radii.radius N A θ 0) N a f d₀
  have hn := d.fit.positive.le
  have hp := zero_lt_one.trans_le hn
  have hS : 0 < S := Real.rpow_pos_of_pos hp _
  refine Readings.axes (r₁:=d.physicalReadings) (r₂:=p.terminalRows)
    (x₁:=X) (x₂:=Y) (j:=Tangent.Radii.count N A θ) (k:=p.grid.part.count)
    hσ hS Q ?_ (fun a ha hQ h₁ h₂ => hₐ a ha h₁ h₂ hQ)
  intro a ha h₁ h₂
  obtain ⟨hm',hL',hl',he⟩ := enlarged_direction hσ ha hm hL hl
  have ha' := hσ.trans_le ha
  have he' : arcDirection b r v (a • ((σ/a) • L)) = e := he
  have hw := hf d hsig hline hP hr hg hq (L:=(σ/a) • L) (v:=v) ha' hm' hL' hl'
  rw [he'] at hw
  exact hw (fun i hi => (h₁ i hi).trans (enlarged_allowance hn ha'.le))
    hrun p hD₀ (fun i hi => (h₂ i hi).trans (enlarged_allowance hn ha'.le))

end Board
end Gauge
end Critical.Shield.Method.Vary
