import Critical.ScoreHeatAligned
import Critical.SpatialRestartCandidate
import Critical.MeterSensorCandidate
import FixedMass.Talenti
import PaperAlignment.PowerCrudeFreeMotion
import Critical.TransitArcGreenShelterFree
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance pcFreeArcFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 1900000
set_option maxRecDepth 3500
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

theorem SensorSetup.front_center {u : ℝ} (h : SensorSetup W φ m B K u)
    (hcover : RestartCover W φ m B K)
    (hsc : Alarm.Selection.Screens W φ m 2 B (crudePrice m+13))
    (hB : 0 < B) (family : Alarm.Family m)
    (hnorm : Collar.normalized m) (hT : TalentiSharpSobolev4) (hh : 103 < m.H)
    (hδ : q.δ ≤ β) (hβ : β ≤ 1/100000000)
    (hg : ∀ᶠ M in atTop, Nonempty (Gauge W φ m B M)) :
    ∀ᶠ R in atTop, ∀ᶠ J in atTop, ∀ θ : ℝ, 0 < θ → θ ≤ 1/5000000000 →
    ∀ᶠ M in atTop, ∀ᶠ N in atTop, ∀ {A C σ : ℝ} {x : State} {s : Gauge W φ m B A}
      (d : Board s (-A,x,0) N θ M),
      d.good = d.room.self_of_nhds.safe (level s N θ (Tangent.Radii.count N A θ)) →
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
      ∀ i, ∀ hi : i < Tangent.Radii.count N A θ, ∀ z, Bound ν₀ 128 (d.freeCentered hi X z)
        (2*(d.propagationCost X i x.2.1 + reserve N (duoScale N σ) +
          Real.exp (-2*A)*duoScale N σ)) := by
  have hp := h.front_supplied hcover hsc hB family hnorm hT hh hδ hβ hg
  have hf := h.front_free hcover hsc hB family hnorm hT hh hδ hβ hg
  have hs := stopped_survey W φ m hB family
    (by linarith only [h.large,historyExponent_nonneg m] : 0 ≤ u)
    hcover h.spatial h.restart hT hh hδ hβ hg
  filter_upwards [hp,hf,hs] with R hp hf hs
  filter_upwards [hp,hf,hs] with J hp hf hs
  obtain ⟨_,_,_,_,hslot⟩ := hs
  intro θ hθ ht
  have hu : θ ≤ 1/100000000 := ht.trans (by norm_num)
  obtain ⟨A₀,h₀'⟩ := eventually_atTop.1 (hslot 1)
  filter_upwards [hp θ hθ ht,hf θ hθ ht] with M hp hf
  obtain ⟨T,hp⟩ := hp
  filter_upwards [hp,hf,FreeSum.rare_volume,
    sampling_budget β hθ (hu.trans (by norm_num)) (show 0 < 256*(1+|M|) by positivity),
    retention W φ m B hh,charged_moment W φ m B hh,
    eventually_ge_atTop A₀,eventually_ge_atTop (96:ℝ),
    eventually_ge_atTop (8*((2+1)+B+1)+2)] with N hp hf hvol hb hre hhi ha hN hB'
  intro A C σ x s d hgood hP hr hg hq b t v L hσ hm hL hl e X H hD hS hscaled
  have hF := hp d hP hr hg hq (v:=v) (L:=L) hσ hm hL hl hD hS
  have hS' : Through (s.rolling (-(-A)) x) P (-A/100) (2*R) := by rwa [neg_neg]
  have he := h₀' A (ha.trans d.fit.low) d d.sensor_signals hP hS' (k:=Tangent.Radii.count N A θ) le_rfl
  have hfilter : d.FilteredAtEnd := ⟨Set.univ,by rw [Set.inter_univ]; exact hgood,permitted_univ m A P⟩
  have hrare := d.filtered_rate hfilter d.sensor_signals (d.fit.positive.le.trans d.fit.low) he.2
  have hw : ‖x.2.1‖ ≤ 1 := by
    rw [Real.norm_eq_abs,abs_of_pos hg]
    nlinarith only [hq,hN,mul_le_mul_of_nonneg_right hN (sq_nonneg x.2.1)]
  have hw₀ : A/2 ≤ -(-A,x,(0:State)).1 := by dsimp;linarith only [s.pos]
  intro j hj y
  have hc := hf hvol d hfilter hgood hP hr hg hq (v:=v) (L:=L) hσ hm hL hl hD hS hscaled j hj y
  have ho : 0 ≤ d.propagationCost X j x.2.1 + reserve N (duoScale N σ) := by
    have hu := (d.reading_nonnegative X j hj.le).1
    have hh := zero_lt_one.trans d.fit.positive
    have hp := hF.positive
    unfold propagationCost reserve
    positivity
  have hv := d.moved_full hj X y hb.kernel.2 (hre d hw₀ hw)
    (hhi d hw₀ hw X hF.flat.velocity) hF.flat.velocity (hN.trans d.fit.low)
    (hB'.trans d.fit.low) hgood hrare ho hc
  rw [two_mul]
  exact d.free_center_bound hj X y hv

theorem T_onemotion_free_arc (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) :
    ∀ᶠ β in 𝓝[>] (0:ℝ), ∀ᶠ B in atTop, ∃ (q : Plan β) (m : Method q.setup),
      (∀ᶠ A in atTop, Nonempty (Gauge W φ m B A)) ∧
      ∀ᶠ R in atTop, ∀ᶠ J in atTop, ∀ θ : ℝ, 0 < θ → θ ≤ 1/5000000000 →
    ∀ᶠ M in atTop, ∀ᶠ N in atTop, ∀ {A C σ : ℝ} {x : State} {s : Gauge W φ m B A}
      (d : Board s (-A,x,0) N θ M),
      d.good = d.room.self_of_nhds.safe (level s N θ (Tangent.Radii.count N A θ)) →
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
      ∀ i, ∀ hi : i < Tangent.Radii.count N A θ, ∀ z, Bound ν₀ 128 (d.freeCentered hi X z)
        (2*(d.propagationCost X i x.2.1 + reserve N (duoScale N σ) +
          Real.exp (-2*A)*duoScale N σ)) := by
  have hT := FixedMass.talenti_sharp_sobolev_four
  filter_upwards [Alarm.Selection.parameters
    (by norm_num : (0:ℝ) < 1/100) (by norm_num) (by norm_num : (0:ℝ) < 1/20000)
    (by norm_num)] with β p
  filter_upwards [p.sensorSetup φ W,p.restart_cover φ W hT,Gauge.exists_large (β:=β) W φ,eventually_gt_atTop (0:ℝ)]
    with B hg hcover hw hb
  obtain ⟨d⟩ := Alarm.Direct.exists_list
  obtain ⟨i,hr,hcal,_⟩ := ((hcover d).and (Trajectory.Chart.calibrated_heat φ W p hT le_rfl hb d)).exists
  let q := p.heatSeed φ W B
  let m := p.heatCandidate φ W B d i
  have hh : 103 < m.H := by unfold m; rw [hcal.score]; norm_num
  have hδ : q.δ ≤ β := hcal.gap.le
  obtain ⟨b⟩ := hcal.family
  have hg' := hg d i
  have hw' := hw q m hcal.step
  exact ⟨q,m,hw',hg'.front_center hr hcal.screens hb b hcal.basis.normalized hT hh hδ p.tiny hw'⟩

end Board
end Gauge
end Critical.Shield.Method.Vary
end
