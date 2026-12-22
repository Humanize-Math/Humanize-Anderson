import PaperAlignment.PowerCrudeFreeCanonical
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance pcFreeDataFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 520000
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

set_option Elab.async false

structure SourceGrid (d : Board s w N θ M) : Prop where
  safe : d.SafeCost
  certified : d.Certified
  rare : (ν₀).real d.goodᶜ ≤ Real.exp (-256*((historyExponent m+62)*A))
  patterns : ∀ i, ∀ hi : i < endIndex, d.PointPatterns hi w.2.1.2.1
  readings : ∀ X : TangentV, ∀ i ≤ endIndex,
    d.physicalReadings.D i X ≤ readingLimit A*‖forward (r₀) w.2.1.2.1 X‖

/-- All velocity-independent estimates can be secured before choosing
the input tangent. A constant arc suffices to obtain the geometric estimates. -/
theorem SensorSetup.free_source_grid {u : ℝ} (h : SensorSetup W φ m B K u)
    (hcover : RestartCover W φ m B K)
    (hsc : Alarm.Selection.Screens W φ m 2 B (crudePrice m+13))
    (hB : 0 < B) (family : Alarm.Family m)
    (hnorm : Collar.normalized m) (hT : TalentiSharpSobolev4) (hh : 103 < m.H)
    (hδ : q.δ ≤ β) (hβ : β ≤ 1/100000000)
    (hg : ∀ᶠ M in atTop, Nonempty (Gauge W φ m B M)) :
    ∀ᶠ R in atTop, ∀ᶠ J in atTop, ∀ θ : ℝ, 0 < θ → θ ≤ 1/5000000000 →
    ∀ᶠ M in atTop, ∀ᶠ N in atTop, ∀ {A : ℝ} {x : State} {s : Gauge W φ m B A}
      (d : Board s (-A,x,0) N θ M),
      d.good = d.room.self_of_nhds.safe (level s N θ (Tangent.Radii.count N A θ)) →
      (-A,x,0) ∈ Plate β J A →
      Through (s.rolling A x) P (-A/100) (2*R) →
      d.SourceGrid ∧ 0 < x.2.1 ∧ ‖x.2.1‖ ≤ 1 := by
  have hp := h.front_supplied hcover hsc hB family hnorm hT hh hδ hβ hg
  have hr := h.trial_readings hB family hT hh hδ hβ hg
  have hs := stopped_survey W φ m hB family
    (by linarith only [h.large,historyExponent_nonneg m] : 0 ≤ u)
    hcover h.spatial h.restart hT hh hδ hβ hg
  filter_upwards [hp,hr,hs] with R hp hr hs
  filter_upwards [hp,hr,hs,eventually_gt_atTop (0:ℝ)] with J hp hr hs hJ
  obtain ⟨_,_,_,_,hslot⟩ := hs
  obtain ⟨A₀,h₀'⟩ := eventually_atTop.1 (hslot 1)
  intro θ hθ ht
  filter_upwards [hp θ hθ ht] with M hp
  obtain ⟨T,hp⟩ := hp
  filter_upwards [hp,hr hθ M,eventually_ge_atTop A₀,eventually_ge_atTop (64:ℝ),
    Tangent.Radii.regime (le_refl (0:ℝ)) hθ (ht.trans (by norm_num))]
    with N hp hr ha hN hreg
  intro A x s d hgood hP hS
  have hsafe : Trajectory.Body.Safe β (2*J) A x := by
    have hu : Trajectory.Body.Safe β (2*J) (- -A) x := hP.2.2
    rwa [neg_neg] at hu
  have hg : 0 < x.2.1 := pos_of_mul_pos_left (Real.pi_pos.trans_le hsafe.strength.1)
    (Real.sqrt_nonneg _)
  have hq : x.2.1^2 * N ≤ 64 := (mul_comm _ _).le.trans (coupling_band d.fit hsafe).2
  have hw : ‖x.2.1‖ ≤ 1 := by
    rw [Real.norm_eq_abs,abs_of_pos hg]
    nlinarith only [hq,hN,mul_le_mul_of_nonneg_right hN (sq_nonneg x.2.1)]
  let b := fun _ : ℝ => (0 : State)
  let e := arcDirection b 0 0 (0 : Coordinates.Kinetic)
  let X := readingVelocity (Tangent.Radii.radius N A θ 0) x.2.1 e
  obtain ⟨u,hu⟩ := ((Set.finite_Iic (Tangent.Radii.count N A θ)).image
    (fun i => d.physicalReadings.D i X)).bddAbove
  let σ := max u 1
  have hσ : 0 < σ := zero_lt_one.trans_le (le_max_right _ _)
  have hD : ∀ i ≤ Tangent.Radii.count N A θ,
      d.physicalReadings.D i X ≤ N^(1/50:ℝ)*σ := by
    intro i hi
    have hu' : d.physicalReadings.D i X ≤ u := hu ⟨i,hi,rfl⟩
    exact hu'.trans ((le_max_left u 1).trans (le_mul_of_one_le_left hσ.le
      (Real.one_le_rpow d.fit.positive.le (by norm_num))))
  have hN' := zero_lt_one.trans d.fit.positive
  have hm : cellMassSpeed A N J σ b 0 := by
    simp [cellMassSpeed,b]
    positivity
  have hV : |σ⁻¹*(0:ℝ)| ≤ 800/Real.sqrt N := by
    rw [mul_zero,abs_zero]
    positivity
  have hF := hp d hP hreg hg hq (L:=0) hσ hm (by simp) hV
  rw [smul_zero] at hF
  have hF' := hF hD hS
  have hS' : Through (s.rolling (-(-A)) x) P (-A/100) (2*R) := by rwa [neg_neg]
  have he := h₀' A (ha.trans d.fit.low) d d.sensor_signals hP hS' (k:=Tangent.Radii.count N A θ) le_rfl
  have hfilter : d.FilteredAtEnd := ⟨Set.univ,by rw [Set.inter_univ]; exact hgood,permitted_univ m A P⟩
  have hrare := d.filtered_rate hfilter d.sensor_signals (d.fit.positive.le.trans d.fit.low) he.2
  refine ⟨⟨hF'.safe,hF'.certified,hrare,hF'.patterns,?_⟩,hg,hw⟩
  exact hr d hP hg hw hS' hF'.safe hF'.certified


end Board
end Gauge
end Critical.Shield.Method.Vary
end
