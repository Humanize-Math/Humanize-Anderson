import Critical.TransitArcGreenShelterReadings
import Critical.TransitArcGreenRemoteRates
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance transitArcGreenShelterFrontFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 475000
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

open Alarm.OffBall
local notation "ind" => level s N θ
variable {χ ρ c u v : ℝ}


open Cubic.Feed (duoScale)
open Tangent.Origin
open Room

structure FrontControls (d : Board s w N θ M) (X : TangentV) (H : ℝ) (T : ℕ) (c : ℝ) : Prop where
  positive : 0 < H
  safe : d.SafeCost
  certified : d.Certified
  pulses : d.Pulses
  retention : d.Retention
  flat : d.FlatScale X H
  factor : forward (r₀) w.2.1.2.1 X ≠ 0 →
    Shot.factor A (r₀) w.2.1.2.1 X ≤ Real.exp (8*A)*H
  patterns : ∀ i, ∀ hi : i < endIndex, d.PointPatterns hi w.2.1.2.1
  steps : ∀ i, ∀ hi : i < endIndex, d.RemoteStep hi X H
  shields : ∀ i, ∀ hi : i < endIndex, d.ShelterMeasures hi X H T c
  alarms : ∀ i, ∀ hi : i < endIndex, d.ShelterAlarm hi X H
  readings : ∀ i < endIndex, d.GreenReadings X i (N^(1/100:ℝ)*H) (greenChoice q).κ

theorem front_limit {σ : ℝ} (hn : 1 ≤ N) (hs : 0 ≤ σ) :
    duoScale N σ ≤ N*σ := by
  unfold duoScale Tangent.Origin.root
  rw [← Real.rpow_mul_natCast (zero_le_one.trans hn)]
  refine mul_le_mul_of_nonneg_right ?_ hs
  exact (Real.rpow_le_rpow_of_exponent_le hn
    (by norm_num : (1:ℝ)/100*(10:ℕ) ≤ 1)).trans_eq (Real.rpow_one N)

theorem front_factor {a g : ℝ} {e : State}
    (ha : 0 ≤ A) (hh : 0 ≤ H)
    (hf : ‖forward a g (readingVelocity a g e)‖ ≤ Real.exp (13*A)*H)
    (hne : forward a g (readingVelocity a g e) ≠ 0) :
    Shot.factor A a g (readingVelocity a g e) ≤ Real.exp (8*A)*H := by
  rw [Shot.factor,if_neg hne,max_le_iff]
  constructor
  · change |(0:ℝ)| ≤ _
    rw [abs_zero]
    positivity
  rw [div_le_iff₀ (Real.exp_pos _),mul_right_comm,←Real.exp_add]
  exact hf.trans (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (by linarith)) hh)

theorem SensorSetup.front_controls {u : ℝ} (h : SensorSetup W φ m B K u)
    (hcover : RestartCover W φ m B K)
    (hsc : Alarm.Selection.Screens W φ m 2 B (crudePrice m+13))
    (hB : 0 < B) (family : Alarm.Family m)
    (hnorm : Collar.normalized m) (hT : TalentiSharpSobolev4) (hh : 103 < m.H)
    (hδ : q.δ ≤ β) (hβ : β ≤ 1/100000000)
    (hg : ∀ᶠ M in atTop, Nonempty (Gauge W φ m B M)) (hd : DecisionJets W φ m B) :
    ∀ᶠ R in atTop, ∀ᶠ J in atTop, ∀ θ M : ℝ, 0 < θ → θ ≤ 1/5000000000 → 1 ≤ M →
    ∃ T : ℕ, ∀ᶠ N in atTop, ∀ {A C σ : ℝ} {x : State} {s : Gauge W φ m B A}
      (d : Board s (-A,x,0) N θ M),
      d.DecisionSignals → d.SensorLine → (-A,x,0) ∈ Plate β J A →
      Regime C N θ → 0 < x.2.1 → x.2.1^2 * N ≤ 64 →
      (∀ k, ∀ hk : k ≤ Tangent.Radii.count N A θ, d.RowSource hk 3) →
      (∀ j, ∀ hj : j < Tangent.Radii.count N A θ, d.RowPanel hj) →
      (∀ j, ∀ hj : j < Tangent.Radii.count N A θ, d.PointPatterns hj x.2.1) →
      ∀ {b : ℝ → State} {t v : ℝ} {L : Coordinates.Kinetic}, 0 < σ →
      cellMassSpeed A N J σ b t → ‖L‖ ≤ 1 → |σ⁻¹*v| ≤ 800/Real.sqrt N →
      let e := arcDirection b t v (σ • L)
      let X := readingVelocity (Tangent.Radii.radius N A θ 0) x.2.1 e
      let H := N^(1/50:ℝ)*σ
      (∀ i ≤ Tangent.Radii.count N A θ, d.physicalReadings.D i X ≤ H) →
      Through (s.rolling A x) P (-A/100) (2*R) →
      d.FrontControls X (duoScale N σ) T (frozenExponent q m.H K+100+14) := by
  have hp := h.shelter_measures hcover hsc hB family hnorm hT hh hδ hβ hg hd
  have ht := h.shelter_readings hcover hsc hB family hnorm hT hh hδ hβ hg hd
  have hs := h.testable hB family hT hh hδ hβ hg hsc
  filter_upwards [hp,ht,hs] with R hp ht hs
  filter_upwards [hp,ht,hs,eventually_ge_atTop (0:ℝ)] with J hp ht hs hJ
  intro θ M hθ hθ' hm'
  obtain ⟨T,hp⟩ := hp θ M hθ hθ'
  obtain ⟨A₀,h₀'⟩ := eventually_atTop.1 (shelter_single q B θ Ω)
  refine ⟨T,?_⟩
  filter_upwards [hp,ht θ M hθ hθ',hs,retention W φ m B hh,
    green_remote_steps W φ m B M hθ (hθ'.trans (by norm_num)) hm',
    eventually_ge_atTop A₀,eventually_ge_atTop (64:ℝ),
    Tangent.Origin.grows.eventually (eventually_ge_atTop (64*(J+40)))]
    with N hp ht hs hret hstep hA hN h₂
  intro A C σ x s d hsig hline hP hr hg hq hrows hpanel hpat b t v L hσ hm hL hl e X H hD hS
  have hL₀ : -(-A,x,(0:State)).1 ≤ 2*A := by dsimp;linarith only [s.pos]
  have hS' : Through (s.rolling (-(-A)) x) P (-A/100) (2*R) := by rwa [neg_neg]
  obtain ⟨hs,hc,hpulse⟩ := hs d hP hL₀ hS' hq
  have hw : ‖x.2.1‖ ≤ 1 := by
    rw [Real.norm_eq_abs,abs_of_pos hg]
    nlinarith only [hq,hN,mul_le_mul_of_nonneg_right hN (sq_nonneg x.2.1)]
  obtain ⟨hH,hv',hx⟩ := d.compensate_jump hσ hm hL hl hJ h₂
  have hX : d.FlatScale X H := d.flat_velocity hg (hσ.le.trans hH) (hv'.trans
    (mul_le_mul (Real.exp_le_exp.mpr (by linarith only [s.pos])) hH hσ.le
      (Real.exp_pos _).le)) hx hD
  have hiH := jump_scale_le d.fit.positive.le hσ.le
  have hD' := fun i hi => (hD i hi).trans hiH
  have hX' : d.FlatScale X (duoScale N σ) :=
    ⟨hX.nonneg.trans hiH, hX.velocity.trans (mul_le_mul_of_nonneg_left hiH (Real.exp_pos _).le),
      hX.initial.trans (mul_le_mul_of_nonneg_left hiH (pow_nonneg s.pos.le _)),hD'⟩
  have ha : A/2 ≤ -(-A,x,(0:State)).1 := by dsimp;linarith only [s.pos]
  have hret := hret d ha hw
  have hσ' : 0 < duoScale N σ := hσ.trans_le (hH.trans hiH)
  have hshield {i : ℕ} (hi : i < Tangent.Radii.count N A θ) :=
    hp d hsig hline hP hL₀ hS' hq hw hr hrows hX' hi
  have hf := front_factor s.pos.le hX'.nonneg hX'.velocity
  refine ⟨hσ',hs,hc,hpulse,hret,hX',hf,hpat,?_,fun _ hj => hshield hj,?_,
    ht d hsig hline hP hr hg hq hrows hpanel hσ hm hL hl hD hS⟩
  · exact fun i hi => hstep d hi hP hg (hc _ hi.le) hret hs hX'.nonneg
      (hD' i hi.le) hX'.velocity hf (hpat i hi)
  intro i hi
  refine h₀' A (hA.trans d.fit.low) d hr hi ?_ (hshield hi)
  rw [show -A/50 = -(1/50)*A by ring]
  exact hpulse hi.le

end Board
end Gauge
end Critical.Shield.Method.Vary
