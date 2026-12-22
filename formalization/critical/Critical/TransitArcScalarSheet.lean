import Critical.TangentDuoCrudeLimit
import Critical.TangentDuoSpinSheetLive
import Critical.TransitArcScalarCeilingRuns

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance arcSheetInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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

def SheetInputs (s : Gauge W φ m B A) (b : ℝ → State) (L : Coordinates.Kinetic)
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
    let bound := fun a =>
      (∀ i ≤ Tangent.Radii.count N A θ, d.physicalReadings.D i X ≤ S*a) ∧
      (∀ i ≤ p.grid.part.count, p.terminalRows.D i Y ≤ S*a)
    (e ≠ 0 → bound (readingLimit A*‖e‖)) ∧
    ∀ ξ : ℝ, ∀ Q : Coordinates.Kinetic, 0 < ξ → ξ • Q = σ • L →
      ‖Q‖ ≤ 1 → cellMassSpeed A N J ξ b r → |ξ⁻¹*v| ≤ 800/Real.sqrt N →
      (e = 0 ∨ ξ ≤ readingLimit A*‖e‖) → bound ξ →
      0 < duoScale N ξ →
      (∀ i, ∀ hi : i < p.grid.part.count, p.SheetFrame hi Y (b r).2.1 (duoScale N ξ)) →
      ∀ i, ∀ hi : i < p.grid.part.count, p.SheetTests hi Y (duoScale N ξ)


theorem SensorSetup.sheet_ceiling {u : ℝ} (h : SensorSetup W φ m B K u)
    (hcover : RestartCover W φ m B K)
    (hsc : Alarm.Selection.Screens W φ m 2 B (crudePrice m+13))
    (hB : 0 < B) (family : Alarm.Family m)
    (hnorm : Collar.normalized m) (hT : TalentiSharpSobolev4) (hh : 103 < m.H)
    (hδ : q.δ ≤ β) (hβ : β ≤ 1/100000000)
    (hv : ∀ᶠ N in atTop, RareVolume N) :
    ∀ᶠ R in atTop, ∀ᶠ J in atTop, ∀ θ : ℝ, 0 < θ → θ ≤ 1/5000000000 →
    ∀ᶠ D₀ in atTop, ∀ᶠ N in atTop, ∀ {A y r v σ C₀ f d₀ M : ℝ} {s : Gauge W φ m B A}
      {b : ℝ → State} {L : Coordinates.Kinetic},
      s.OrbitSite b r v y N σ J R C₀ L →
      SheetInputs s b L r v σ N θ M D₀ J R f d₀ hβ →
      CeilingTests s b L r v σ N θ M D₀ J R f d₀ hβ := by
  obtain ⟨T,hT'⟩ := eventually_atTop.1 hv
  filter_upwards [h.spin_frames hcover hsc hB family hnorm hT hh hδ hβ] with R ht
  filter_upwards [ht,eventually_ge_atTop (0:ℝ)] with J ht hJ
  intro θ hθ hu
  filter_upwards [ht θ hθ hu] with D₀ ht
  filter_upwards [ht,eventually_ge_atTop T,eventually_ge_atTop (64:ℝ)] with N ht hn hN
  intro A y r v σ C₀ f d₀ M s b L site htest
  intro d p hd hp hfil hmend hsig hline hD hpath e r₀ X Y S bound
  obtain ⟨hb,hspin⟩ := htest d p hd hp hfil hmend hsig hline hD hpath
  refine ⟨hb,?_⟩
  intro ξ Q hξ he hQ hm hl hscaled hbound i hi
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
  have hga' : 1 ≤ (b r).2.1*(2*A) := by linarith only [hga]
  have hratio : forward (Tangent.Radii.radius A A θ 0) (b r).2.1 Y = 0 ∨
      ξ ≤ readingLimit A * ‖forward (Tangent.Radii.radius A A θ 0) (b r).2.1 Y‖ := by
    unfold Y
    rw [Gauge.reading_forward (p.grid.fit.pos (Nat.zero_le _)) hg']
    rcases hscaled with hzero|hbound
    · left
      change e = 0 at hzero
      rw [hzero]
      rfl
    right
    exact hbound.trans (mul_le_mul_of_nonneg_left
      ((norm_fst_le (e,(0:State))).trans (norm_snd_le ((0:ℝ),e,(0:State)))) (readingLimit_pos _).le)
  have hf := ht d p hmend (plate_grow hJ site.safe) hg' hq hrun (v:=v) (L:=Q) hξ hm hQ hl
  rw [he] at hf
  have hframe : ∀ k, ∀ hk : k < p.grid.part.count,
      p.SheetFrame hk Y (b r).2.1 (duoScale N ξ) :=
    fun k hk => hf hratio k hk (hbound.2 k hk.le)
  have hpos : 0 < duoScale N ξ := by
    have hnp := zero_lt_one.trans d.fit.positive
    unfold duoScale Tangent.Origin.root
    positivity
  exact (hframe i hi).realize (hT' A (hn.trans d.fit.low)) hga'
    (hspin ξ Q hξ he hQ hm hl hscaled hbound hpos hframe i hi)

end Board
end Gauge
end Critical.Shield.Method.Vary
