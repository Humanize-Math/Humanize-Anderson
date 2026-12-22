import Critical.TransitArcGreenShelterSetup
import Critical.TransitArcGreenActive
import Critical.TransitArcGreenRowPanel
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance transitArcGreenShelterReadingsFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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
open Shot.Backheat Room Even.Pieces

theorem SensorSetup.shelter_readings {u : ℝ} (h : SensorSetup W φ m B K u)
    (hcover : RestartCover W φ m B K)
    (hsc : Alarm.Selection.Screens W φ m 2 B (crudePrice m+13))
    (hB : 0 < B) (family : Alarm.Family m)
    (hnorm : Collar.normalized m) (hT : TalentiSharpSobolev4) (hh : 103 < m.H)
    (hδ : q.δ ≤ β) (hβ : β ≤ 1/100000000)
    (hg : ∀ᶠ M in atTop, Nonempty (Gauge W φ m B M)) (hd : DecisionJets W φ m B) :
    ∀ᶠ R in atTop, ∀ᶠ J in atTop, ∀ θ M : ℝ, 0 < θ → θ ≤ 1/5000000000 →
    ∀ᶠ N in atTop, ∀ {A C σ : ℝ} {x : State} {s : Gauge W φ m B A}
      (d : Board s (-A,x,0) N θ M),
      d.DecisionSignals → d.SensorLine → (-A,x,0) ∈ Plate β J A →
      Regime C N θ → 0 < x.2.1 → x.2.1^2 * N ≤ 64 →
      (∀ k, ∀ hk : k ≤ Tangent.Radii.count N A θ, d.RowSource hk 3) →
      (∀ j, ∀ hj : j < Tangent.Radii.count N A θ, d.RowPanel hj) →
      ∀ {b : ℝ → State} {t v : ℝ} {L : Coordinates.Kinetic}, 0 < σ →
      cellMassSpeed A N J σ b t → ‖L‖ ≤ 1 → |σ⁻¹*v| ≤ 800/Real.sqrt N →
      let e := arcDirection b t v (σ • L)
      let X := readingVelocity (Tangent.Radii.radius N A θ 0) x.2.1 e
      let H := N^(1/50:ℝ)*σ
      (∀ i ≤ Tangent.Radii.count N A θ, d.physicalReadings.D i X ≤ H) →
      Through (s.rolling A x) P (-A/100) (2*R) →
      ∀ i < Tangent.Radii.count N A θ,
        d.GreenReadings X i (N^(1/100:ℝ)*duoScale N σ) (greenChoice q).κ := by
  have hn := historyExponent_nonneg m
  have hc : 0 ≤ frozenExponent q m.H K+1 := by linarith only [slot_exponent m K]
  have hu : 0 ≤ u := by linarith only [h.large,hn]
  have hcost : 0 ≤ 2*historyExponent m+60 := by linarith only [hn]
  have hp := green_components W φ m hB family hc hu h.motion h.restart hT hh hδ hβ hg hcost
  have hscale := flat_128 W φ m B hnorm (by linarith only [hh])
  have hjump := h.green_jump hcover hsc hB family hnorm hT hh hδ hβ hg hd
  have ho := green_observed W φ m hB family family.profiles
    (ζ₀:=plateDepth (frozenExponent q m.H K)) h.spatial hT hh hδ hβ hg
  have hs := h.testable hB family hT hh hδ hβ hg hsc
  have hv := h.flat_views hcover hB family hnorm hT hh hδ hβ hg hd
  have hw := h.green_checks hcover hB family hT hh hδ hβ hg hd
  let L₁ := frozenExponent q m.H K+100
  have hl₁ : 10 ≤ L₁ := by unfold L₁; linarith only [frozenExponent_nonneg m K]
  have hζ : 256*((L₁+14)+2)+1 ≤ 8*(plateDepth (frozenExponent q m.H K)).val := by
    have hm : 256*(frozenExponent q m.H K+12) ≤ (plateDepth (frozenExponent q m.H K)).val :=
      le_max_right _ _
    unfold L₁
    linarith only [hm,frozenExponent_history m K,historyExponent_nonneg m]
  have hu : 256*((L₁+14)+2)+1 ≤ 256*((u+1)+2) := by
    unfold L₁
    linarith only [h.large']
  filter_upwards [hp,hjump,ho,hs,hv,hw] with R hp hjump ho hs hv hw
  filter_upwards [hp,hjump,ho,hs,hv,hw,eventually_ge_atTop (0:ℝ)] with J hp hjump ho hs hv hw hJ
  intro θ M hθ ht
  obtain ⟨χ,_,_,_,_,hχ,_,_,_,hv⟩ := hv θ M hθ
  obtain ⟨r,o,hw⟩ := hw θ M hθ
  let D := 4*(r+2)+3
  obtain ⟨A₀,he⟩ := eventually_atTop.1 ((eventual_margin θ D 1).and green_exponent)
  filter_upwards [hp,hjump θ M hθ, ho hχ (overhead θ D + (r+13)) o θ M,
    hs,hv,hw,hscale, retention W φ m B hh,
    sharp_green_moments W φ m B hh (by decide : 0 < (128:ℕ)),count_length θ,
    eventually_ge_atTop |M|, eventually_ge_atTop A₀,eventually_ge_atTop (64:ℝ),
    Tangent.Origin.grows.eventually (eventually_ge_atTop (64*(J+40)))]
    with N hp hjump ho hs hv hw₀ hscale hret hY hlen hM he₀ hN h₂
  intro A C σ x s d hsig hline hP hr hg hq hrows hpanel b t v L hσ hm hL hl e X H hD hS
  have hL₀ : -(-A,x,(0:State)).1 ≤ 2*A := by dsimp;linarith only [s.pos]
  have hS' : Through (s.rolling (-(-A)) x) P (-A/100) (2*R) := by rwa [neg_neg]
  obtain ⟨hs,hc,_⟩ := hs d hP hL₀ hS' hq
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
  have hscale := hscale d hs ha hw hX'
  obtain ⟨hprice,hsmall⟩ := he A (he₀.trans d.fit.low)
  have hC := hjump d hsig hline hP hr hg hq hσ hm hL hl hD hS
  intro i hi
  obtain ⟨E,hrep,_⟩ := hv d hsig hline hs hc hP hS' hw hr hX' i hi
  obtain ⟨hl',hu'⟩ := green_radii d.fit hr ht hi
  have hrad := (le_mul_of_one_le_left (d.fit.pos hi.le).le (by norm_num : (1:ℝ) ≤ 2)).trans hl'
  have hg' := hp d hP hS' hr hX'.nonneg hi hl' hu' hscale
  have h₀' : duoScale N σ ≤ N^(1/100:ℝ)*duoScale N σ :=
    le_mul_of_one_le_left hX'.nonneg (Real.one_le_rpow d.fit.positive.le (by norm_num))
  refine GreenReadings.raise (hg' ?_).1 (zero_le_one.trans d.fit.positive.le) h₀'
  refine ho d hP (by simp) hS' hi hrad hu' hsig hrep.cells hu hζ hs hc hr hw hX'
    ?_ ?_ (hC i hi)
  · exact d.green_slot hi hP hr hret hs hc
      ((Nat.cast_le.mpr (show i+1 ≤ Tangent.Radii.count N A θ from hi)).trans (hlen d.fit))
      (hM.trans d.fit.low) hl₁ hprice hsmall hX' hrep
      (by linarith only [frozenExponent_history m K])
      (hw₀ d hsig hline hP hS' hw hr hs hX' hrows hi E)
      (hY d ha hw X hX'.velocity)
  intro p
  exact (hpanel i hi (hc _ hi.le) hret hs hX'.nonneg (hD' i hi.le) hX'.velocity p).mono
    (mul_le_mul_of_nonneg_right (by change 10 ≤ Tangent.Origin.root N;linarith only [h₂,hJ]) hX'.nonneg)

end Board
end Gauge
end Critical.Shield.Method.Vary
