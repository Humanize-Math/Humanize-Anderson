import Critical.TangentDuoCrudeLimit
import Critical.TransitArcGreenShelterSupplied
import Critical.AnnulusFreeRareApplied
import Critical.TangentQuarticSlope
import Critical.MeterSensorSignals
import Critical.AnnulusFreePermitted
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance transitArcGreenShelterMoveFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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
open Shot.Backheat Room FreeSum

theorem SensorSetup.front_free {u : ℝ} (h : SensorSetup W φ m B K u)
    (hcover : RestartCover W φ m B K)
    (hsc : Alarm.Selection.Screens W φ m 2 B (crudePrice m+13))
    (hB : 0 < B) (family : Alarm.Family m)
    (hnorm : Collar.normalized m) (hT : TalentiSharpSobolev4) (hh : 103 < m.H)
    (hδ : q.δ ≤ β) (hβ : β ≤ 1/100000000)
    (hg : ∀ᶠ M in atTop, Nonempty (Gauge W φ m B M)) :
    ∀ᶠ R in atTop, ∀ᶠ J in atTop, ∀ θ : ℝ, 0 < θ → θ ≤ 1/5000000000 →
    ∀ᶠ M in atTop, ∀ᶠ N in atTop, RareVolume N → ∀ {A C σ : ℝ} {x : State} {s : Gauge W φ m B A}
      (d : Board s (-A,x,0) N θ M),
      d.FilteredAtEnd → d.good = d.room.self_of_nhds.safe (level s N θ (Tangent.Radii.count N A θ)) →
      (-A,x,0) ∈ Plate β J A →
      Regime C N θ → 0 < x.2.1 → x.2.1^2 * N ≤ 64 →
      ∀ {b : ℝ → State} {t v : ℝ} {L : Coordinates.Kinetic}, 0 < σ →
      cellMassSpeed A N J σ b t → ‖L‖ ≤ 1 → |σ⁻¹*v| ≤ 800/Real.sqrt N →
      let e := arcDirection b t v (σ • L)
      let X := readingVelocity (Tangent.Radii.radius N A θ 0) x.2.1 e
      let H := N^(1/50:ℝ)*σ
      (∀ i ≤ Tangent.Radii.count N A θ, d.physicalReadings.D i X ≤ H) →
      Through (s.rolling A x) P (-A/100) (2*R) →
      (e = 0 ∨ σ ≤ readingLimit A*‖e‖) →
      ∀ i, ∀ hi : i < Tangent.Radii.count N A θ, ∀ z, eLpNorm (d.moved hi X z) 128
        (d.pointLaw (i+1)) ≤ ENNReal.ofReal
          (d.propagationCost X i x.2.1 + reserve N (duoScale N σ)) := by
  have hp := h.front_supplied hcover hsc hB family hnorm hT hh hδ hβ hg
  have hslope := mid_power W φ m hB family K h.spatial_plus hT hh hδ hβ hg
    (sensor_jets W φ m B) ((le_max_right _ _).trans h.width) h.localized
  have hs := stopped_survey W φ m hB family
    (by linarith only [h.large,historyExponent_nonneg m] : 0 ≤ u)
    hcover h.spatial h.restart hT hh hδ hβ hg
  filter_upwards [hp,hslope,hs] with R hp hslope hs
  filter_upwards [hp,hslope,hs] with J hp hslope hs
  obtain ⟨_,_,_,_,hslot⟩ := hs
  intro θ hθ ht
  have hu : θ ≤ 1/100000000 := ht.trans (by norm_num)
  let c := 2*historyExponent m+60
  have hmove := actual_move W φ m hB family K h.localized hh (sensor_jets W φ m B) c hθ hu
  obtain ⟨A₀,h₀'⟩ := eventually_atTop.1 ((hslot 1).and (hslope hθ hu))
  filter_upwards [hp θ hθ ht,hmove] with M hp hmove
  obtain ⟨T,hp⟩ := hp
  filter_upwards [hp,hmove,flat_128 W φ m B hnorm (by linarith only [hh]),
    eventually_ge_atTop A₀,eventually_ge_atTop (64:ℝ)] with N hp hmove hscale ha hN
  intro hvol A C σ x s d hfilter hgood hP hr hg hq b t v L hσ hm hL hl e X H hD hS hscaled
  have hF := hp d hP hr hg hq hσ hm hL hl hD hS
  have hS' : Through (s.rolling (-(-A)) x) P (-A/100) (2*R) := by rwa [neg_neg]
  obtain ⟨hslot,hslope⟩ := h₀' A (ha.trans d.fit.low)
  have he := hslot d d.sensor_signals hP hS' (k:=Tangent.Radii.count N A θ) le_rfl
  have hrare := d.filtered_rate hfilter d.sensor_signals (d.fit.positive.le.trans d.fit.low) he.2
  have hw : ‖x.2.1‖ ≤ 1 := by
    rw [Real.norm_eq_abs,abs_of_pos hg]
    nlinarith only [hq,hN,mul_le_mul_of_nonneg_right hN (sq_nonneg x.2.1)]
  have hw₀ : A/2 ≤ -(-A,x,(0:State)).1 := by dsimp;linarith only [s.pos]
  have hsc := hscale d hF.safe hw₀ hw hF.flat
  have hnorm' : forward (Tangent.Radii.radius N A θ 0) x.2.1 X = 0 ∨
      σ ≤ readingLimit A*‖forward (Tangent.Radii.radius N A θ 0) x.2.1 X‖ := by
    unfold X
    rw [Gauge.reading_forward (d.fit.pos (Nat.zero_le _)) hg]
    rcases hscaled with hzero|hbound
    · left
      rw [hzero]
      rfl
    right
    exact hbound.trans (mul_le_mul_of_nonneg_left
      ((norm_fst_le (e,(0:State))).trans (norm_snd_le ((0:ℝ),e,(0:State)))) (readingLimit_pos _).le)
  intro j hj
  refine hmove hvol d d.sensor_signals hP hgood hrare hF.safe hF.certified hr hg hw
    hF.positive hσ.le (front_limit d.fit.positive.le hσ.le) hnorm' hF.factor hF.flat hsc hj
    (fun i _ _ => hslope d hP hS' i) ?_ ?_ (hF.shields j hj) (hF.alarms j hj).remote
    (hF.steps j hj) ?_ (hF.patterns j hj)
  · rw [show -A/50 = -(1/50)*A by ring]
    exact hF.pulses hj.le
  · intro k hk
    exact hF.readings k (by omega)
  intro hj'
  have hc := hF.certified j hj'.le
  unfold rowDen
  rw [hc.1]
  exact hc.2.1.trans (neg_le_abs _)

end Board
end Gauge
end Critical.Shield.Method.Vary
