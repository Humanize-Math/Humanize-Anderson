import Critical.TangentDuoCrudeLimit
import Critical.TransitArcGreenAtPrice
import Critical.TransitArcGreenPrice
import Critical.TransitArcScalarPaired
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance arcPairedCeilingFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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

/-- It suffices to check a single ceiling for the two sets of readings.
The terminal tests only use directions below that ceiling or the zero direction. -/
def CeilingTests (s : Gauge W φ m B A) (b : ℝ → State) (L : Coordinates.Kinetic)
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
      ∀ i, ∀ hi : i < p.grid.part.count,
        p.SpinSheet hi Y (b r).2.1 (duoScale N ξ) ∧ p.SpinNear hi Y (duoScale N ξ)

theorem SensorSetup.paired_ceiling {u : ℝ} (h : SensorSetup W φ m B K u)
    (hcover : RestartCover W φ m B K)
    (hsc : Alarm.Selection.Screens W φ m 2 B (crudePrice m+13))
    (hB : 0 < B) (family : Alarm.Family m)
    (hnorm : Collar.normalized m) (hT : TalentiSharpSobolev4) (hh : 103 < m.H)
    (hδ : q.δ ≤ β) (hβ : β ≤ 1/100000000)
    (hg : ∀ᶠ M in atTop, Nonempty (Gauge W φ m B M)) :
    ∀ᶠ R in atTop, ∀ᶠ J in atTop, ∀ θ : ℝ, 0 < θ → θ ≤ 1/5000000000 →
    ∀ᶠ M in atTop, ∀ᶠ D₀ in atTop,
    ∀ᶠ N in atTop, RareVolume N → ∀ {A y r v σ C₀ f d₀ K₀ H : ℝ} {s : Gauge W φ m B A}
      {b : ℝ → State} {L : Coordinates.Kinetic},
      s.OrbitSite b r v y N σ J R C₀ L →
      CeilingTests s b L r v σ N θ M D₀ J R f d₀ hβ →
      PairedReturn s b L r v σ N θ M D₀ J R C₀ f d₀ K₀ H hβ := by
  have ht := h.paired_at_price hcover hsc hB family hnorm hT hh hδ hβ hg
  filter_upwards [ht] with R ht
  filter_upwards [ht,eventually_ge_atTop (1:ℝ)] with J ht hJ
  intro θ hθ hu
  filter_upwards [ht θ hθ hu] with M ht
  filter_upwards [ht] with D₀ ht
  filter_upwards [ht,eventually_ge_atTop (1:ℝ)] with N ht hN
  intro hvol A y r v σ C₀ f d₀ K₀ H s b L site htest
  intro d p hd hp hfil hmend hsig hline hD hpath e r₀ X Y S a ha hearly hlate _hprob hL hm hl _hrow
  obtain ⟨hb,hspin⟩ := htest d p hd hp hfil hmend hsig hline hD hpath
  have ha' := site.positive.trans_le ha
  have hs : a • ((σ/a) • L) = σ • L := by
    rw [smul_smul,mul_div_cancel₀ _ ha'.ne']
  have hred := ceiling_direction hN d.fit.low hJ ha' hm hL hl
  rw [hs] at hred
  obtain ⟨ξ,Q,hξ,hξa,hmo,hQ,hv,he,hclip,hcase⟩ := hred
  have hcost : (∀ i ≤ Tangent.Radii.count N A θ, d.physicalReadings.D i X ≤ S*ξ) ∧
      (∀ i ≤ p.grid.part.count, p.terminalRows.D i Y ≤ S*ξ) := by
    rcases hcase with hsame|⟨hc,hne,_⟩
    · rw [hsame]
      exact ⟨hearly,hlate⟩
    rw [hc]
    exact hb hne
  have hst := ht hvol d p hd hp hfil hmend hpath site.interior site.safe site.free
    (v:=v) (L:=Q) hξ hQ hmo hv
  rw [he] at hst
  exact (hst hclip hcost.1 hcost.2 (hspin ξ Q hξ he hQ hmo hv hclip hcost)).dilate hξa

end Board
end Gauge
end Critical.Shield.Method.Vary
