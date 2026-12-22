import Critical.TransitArcGreenTogether
import Critical.TransitArcGreenJump
import Critical.TransitArcGreenPrefix
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance transitArcGreenActiveFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 690000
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


open Cubic.Feed (duoScale)
open Tangent.Origin
open Room

theorem jump_scale_le {N σ : ℝ} (hn : 1 ≤ N) (hs : 0 ≤ σ) :
    N^(1/50:ℝ)*σ ≤ duoScale N σ := by
  unfold duoScale root
  rw [← Real.rpow_mul_natCast (zero_le_one.trans hn)]
  exact mul_le_mul_of_nonneg_right (Real.rpow_le_rpow_of_exponent_le hn (by norm_num)) hs

theorem SensorSetup.transfer_observed {u : ℝ} (h : SensorSetup W φ m B K u)
    (hcover : RestartCover W φ m B K)
    (hsc : Alarm.Selection.Screens W φ m 2 B (crudePrice m+13))
    (hB : 0 < B) (family : Alarm.Family m)
    (hnorm : Collar.normalized m) (hT : TalentiSharpSobolev4) (hh : 103 < m.H)
    (hδ : q.δ ≤ β) (hβ : β ≤ 1/100000000)
    (hg : ∀ᶠ M in atTop, Nonempty (Gauge W φ m B M)) (hd : DecisionJets W φ m B) :
    ∀ᶠ R in atTop, ∀ᶠ J in atTop, ∀ θ M : ℝ, 0 < θ → θ ≤ 1/5000000000 →
    ∃ (χ : ℝ) (r D f n : ℕ), 0 < χ ∧ 1 ≤ f ∧
      f+2+2*(4*n)+3 ≤ D ∧ pdepth θ (f+2+2*(4*n)) ≤ r ∧
    ∀ (T o : ℕ) {c : ℝ}, 256*(c+2)+1 ≤ 256*((u+1)+2) →
    256*(c+2)+1 ≤ 8*(plateDepth (frozenExponent q m.H K)).val →
    ∀ᶠ N in atTop, ∀ {A C σ : ℝ} {x : State} {s : Gauge W φ m B A}
      (d : Board s (-A,x,0) N θ M),
      d.DecisionSignals → d.SensorLine → (-A,x,0) ∈ Plate β J A →
      Regime C N θ → 0 < x.2.1 → x.2.1^2 * N ≤ 64 →
      ∀ {b : ℝ → State} {t v : ℝ} {L : Coordinates.Kinetic}, 0 < σ →
      cellMassSpeed A N J σ b t → ‖L‖ ≤ 1 → |σ⁻¹*v| ≤ 800/Real.sqrt N →
      let e := arcDirection b t v (σ • L)
      let X := readingVelocity (Tangent.Radii.radius N A θ 0) x.2.1 e
      let H := N^(1/50:ℝ)*σ
      (∀ i ≤ Tangent.Radii.count N A θ, d.physicalReadings.D i X ≤ H) →
      Through (s.rolling A x) P (-A/100) (2*R) →
      ∀ i, ∀ hi : i < Tangent.Radii.count N A θ,
      (∀ E : Set (ℕ → Ω), d.FrozenSurvey (i+1) f n u χ (frozenExponent q m.H K+1) E →
        d.Relaxed hi X r D f n u H χ E → d.LateRows hi X (duoScale N σ) c T o) →
      (∀ p : PT, Bound (d.pointLaw (i+1)) 128
        (fun z => Reading.report (d.site hi.le).positive (d.current (k:=i+1) hi.le hi X z) p)
          (N^(1/100:ℝ)*duoScale N σ)) →
      ∀ y : PT, eLpNorm (d.transferError hi X y) 128 (d.pointLaw (i+1)) ≤
        ENNReal.ofReal (reserve N (duoScale N σ)) := by
  have hp := h.flat_green hsc hB family hnorm hT hh hδ hβ hg
  have hq := h.green_jump hcover hsc hB family hnorm hT hh hδ hβ hg hd
  have ho := green_observed W φ m hB family family.profiles
    (ζ₀:=plateDepth (frozenExponent q m.H K)) h.spatial hT hh hδ hβ hg
  have hs := h.testable hB family hT hh hδ hβ hg hsc
  have hv := h.flat_views hcover hB family hnorm hT hh hδ hβ hg hd
  filter_upwards [hp,hq,ho,hs,hv] with R hp hq ho hs hv
  filter_upwards [hp,hq,ho,hs,hv,eventually_ge_atTop (0:ℝ)] with J hp hq ho hs hv hJ
  intro θ M hθ ht
  obtain ⟨χ,r,D,f,n,hχ,hf,hD,hr,hv⟩ := hv θ M hθ
  refine ⟨χ,r,D,f,n,hχ,hf,hD,hr,?_⟩
  intro T o c hu hζ
  filter_upwards [hp θ M hθ ht, hq θ M hθ, ho hχ T o θ M, hs, hv,
    eventually_ge_atTop (64:ℝ), Tangent.Origin.grows.eventually (eventually_ge_atTop (64*(J+40)))]
    with N hp hjump ho hs hv hN h₂
  intro A C σ x s d hsig hline hP hr hg hq b t v L hσ hm hL hl e X H hD hS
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
  have hrel := hv d hsig hline hs hc hP hS' hw hr hX
  have hiH := jump_scale_le d.fit.positive.le hσ.le
  have hD' := fun i hi => (hD i hi).trans hiH
  have hX' : d.FlatScale X (duoScale N σ) :=
    ⟨hX.nonneg.trans hiH, hX.velocity.trans (mul_le_mul_of_nonneg_left hiH (Real.exp_pos _).le),
      hX.initial.trans (mul_le_mul_of_nonneg_left hiH (pow_nonneg s.pos.le _)),hD'⟩
  have hjo := hjump d hsig hline hP hr hg hq hσ hm hL hl hD hS
  intro i hi hrows hprev
  apply hp d hP hr hg hq hσ hm hL hl hD' hS i hi
  obtain ⟨E,hrep,hy⟩ := hrel i hi
  obtain ⟨hl',hu'⟩ := green_radii d.fit hr ht hi
  have hrad := (le_mul_of_one_le_left (d.fit.pos hi.le).le (by norm_num : (1:ℝ) ≤ 2)).trans hl'
  exact ho d hP (by simp) hS' hi hrad hu' hsig hrep.cells hu hζ hs hc hr hw hX'
    (hrows E hrep hy) hprev (hjo i hi)

end Board
end Gauge
end Critical.Shield.Method.Vary
