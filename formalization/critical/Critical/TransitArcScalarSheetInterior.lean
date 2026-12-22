import Critical.TangentDuoCrudeLimit
import Critical.TangentDuoSpinSheetComplete
import Critical.TransitArcScalarSheetRuns

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance arcSheetInteriorInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 1240000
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

open Room LinearFlow
open Tangent.Match

open Cubic.Feed (endPrice traceBudget)


open Cubic.Feed (duoScale)
open FreeSum

def ReadingCeiling (s : Gauge W φ m B A) (b : ℝ → State) (L : Coordinates.Kinetic)
    (r v σ N θ M D₀ J R f d₀ : ℝ) (hβ : β ≤ 1/100000000) : Prop :=
  ∀ (d : Board s (-A,b r,0) N θ M) (p : FlatBoard d.room.self_of_nhds θ D₀),
    d.good = d.room.self_of_nhds.safe (level s N θ (Tangent.Radii.count N A θ)) →
    p.good = d.room.self_of_nhds.safe (s.grid.firstFace (-β*A)) →
    d.FilteredAtEnd → p.MeasuredEnd →
    d.DecisionSignals → d.SensorLine → |D₀| ≤ A →
    PathInputs W φ m B J R f d₀ N A hβ →
    let e := arcDirection b r v (σ • L)
    let r₀ := Tangent.Radii.radius N A θ 0
    let X := readingVelocity r₀ (b r).2.1 e
    let Y := readingVelocity (Tangent.Radii.radius A A θ 0) (b r).2.1 e
    let S := N^(1/50:ℝ)
    e ≠ 0 →
      (∀ i ≤ Tangent.Radii.count N A θ, d.physicalReadings.D i X ≤ S*(readingLimit A*‖e‖)) ∧
      (∀ i ≤ p.grid.part.count, p.terminalRows.D i Y ≤ S*(readingLimit A*‖e‖))

def InteriorChecks (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (m : Method q.setup) (B N J R θ M D₀ : ℝ) : Prop :=
    ∀ {A σ : ℝ} {x : State} {s : Gauge W φ m B A}
      (d : Board s (-A,x,0) N θ M)
      (p : FlatBoard d.room.self_of_nhds θ D₀),
      p.MeasuredEnd → |D₀| ≤ A → d.DecisionSignals → d.SensorLine → (-A,x,0) ∈ Plate β J A →
      0 < x.2.1 → x.2.1^2 * N ≤ 64 →
      Through (s.sample x) P (-β*A) (2*R) →
      ∀ {b : ℝ → State} {r v : ℝ} {L : Coordinates.Kinetic}, 0 < σ →
      cellMassSpeed A N J σ b r → ‖L‖ ≤ 1 → |σ⁻¹*v| ≤ 800/Real.sqrt N →
      let e := arcDirection b r v (σ • L)
      let X := readingVelocity (Tangent.Radii.radius A A θ 0) x.2.1 e
      e ≠ 0 →
      (∀ j ≤ p.grid.part.count, p.terminalRows.D j X ≤ N^(1/50:ℝ)*σ) →
      (∀ j, ∀ hj : j < p.grid.part.count, p.SheetFrame hj X x.2.1 (duoScale N σ)) →
      ∀ i, ∀ hi : i < p.grid.part.count,
        p.SpinAxis hi X (duoScale N σ) ∧ p.SpinNear hi X (duoScale N σ) ∧
        p.SpinPrecise hi X (duoScale N σ)

theorem SensorSetup.sheet_inputs {u : ℝ} (g : SensorSetup W φ m B K u)
    (hcover : RestartCover W φ m B K)
    (hsc : Alarm.Selection.Screens W φ m 2 B (crudePrice m+13))
    (hB : 0 < B) (family : Alarm.Family m)
    (hT : TalentiSharpSobolev4) (hh : 103 < m.H)
    (hδ : q.δ ≤ β) (hβ : β ≤ 1/100000000)
    (hgauge : ∀ᶠ M in atTop, Nonempty (Gauge W φ m B M)) (hd : DecisionJets W φ m B)
    (hpat : Room.TerminalPatterns W φ m B K) :
    ∀ᶠ R in atTop, ∀ᶠ J in atTop, ∀ θ : ℝ, 0 < θ → θ ≤ 1/5000000000 →
    ∀ᶠ D₀ in atTop, ∀ᶠ N in atTop, ∀ M,
    InteriorChecks W φ m B N J R θ M D₀ →
    ∀ {A y r v σ C₀ f d₀ : ℝ} {s : Gauge W φ m B A}
      {b : ℝ → State} {L : Coordinates.Kinetic},
      s.OrbitSite b r v y N σ J R C₀ L →
      ReadingCeiling s b L r v σ N θ M D₀ J R f d₀ hβ →
      SheetInputs s b L r v σ N θ M D₀ J R f d₀ hβ := by
  filter_upwards [g.sheet_complete hcover hsc hB family hT hh hδ hβ hgauge hd hpat] with R ht
  filter_upwards [ht,eventually_ge_atTop (0:ℝ)] with J ht hJ
  intro θ hθ hu
  filter_upwards [ht θ hθ (by linarith only [hu])] with D₀ ht
  filter_upwards [ht,eventually_ge_atTop (64:ℝ)] with N ht hN
  intro M hc A y r v σ C₀ f d₀ s b L site hceil
  intro d p hd' hp hfil hmend hsig hline hD hpath e r₀ X Y S bound
  refine ⟨hceil d p hd' hp hfil hmend hsig hline hD hpath,?_⟩
  intro ξ Q hξ he hQ hm hl _hscaled hbound hpos hf i hi
  have hg' := (hpath.scalar site.interior site.safe site.free d.fit).positive
  have hq : (b r).2.1^2 * N ≤ 64 := (mul_comm _ _).le.trans (coupling_band d.fit site.safe).2
  have hrun : Through (s.sample (b r)) P (-β*A) (2*R) := by
    intro k hk t ht₀ _
    linarith only [site.interior.bound k hk t ht₀,abs_nonneg (heightAt (s.sample (b r)) P k t)]
  have hw : (b r).2.1 ≤ 1 := by
    nlinarith only [hq,hN,mul_le_mul_of_nonneg_right hN (sq_nonneg (b r).2.1)]
  have hga : 1 ≤ (b r).2.1*A := by
    have hc := (coupling_band d.fit site.safe).1
    have hc' := mul_le_mul_of_nonneg_left (show (b r).2.1^2 ≤ (b r).2.1 by nlinarith only [mul_le_mul_of_nonneg_left hw hg'.le])
      (show 0 ≤ N by linarith only [hN])
    linarith only [hc,hc',mul_le_mul_of_nonneg_left d.fit.low hg'.le]
  have hP := plate_grow hJ site.safe
  refine ht d p ((le_abs_self _).trans hD) hP hga hq hrun hi (hf i hi) hpos ?_
  intro hne
  have he' : e ≠ 0 := by
    intro hz
    apply hne
    unfold Y
    rw [Gauge.reading_forward (p.grid.fit.pos (Nat.zero_le _)) hg',hz]
    rfl
  have hc' := hc d p hmend hD hsig hline hP hg' hq hrun (v:=v) (L:=Q) hξ hm hQ hl
  rw [he] at hc'
  exact hc' he' hbound.2 hf i hi

end Board
end Gauge
end Critical.Shield.Method.Vary
