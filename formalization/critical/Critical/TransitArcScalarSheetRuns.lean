import Critical.TransitArcScalarSheet

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance arcSheetParametersInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 680000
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

open FreeSum


def SheetRuns (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (m : Method q.setup) (B R : ℝ) (hβ : β ≤ 1/100000000) : Prop :=
  ∀ᶠ J in atTop, ∀ C₀ ≥ (0:ℝ), ∀ η > (0:ℝ),
    ∃ θ : ℝ, 0 < θ ∧ θ ≤ η ∧ ∀ᶠ M in atTop,
    ∀ c > (0:ℝ), ∀ F ≥ (0:ℝ), ∀ T > (0:ℝ),
      ∃ f d₀ D₀ : ℝ, 0 < f ∧ f ≤ c ∧ F ≤ d₀ ∧ T ≤ D₀ ∧
        ∀ᶠ N in atTop, ∀ {A y r v σ : ℝ} {s : Gauge W φ m B A}
          {b : ℝ → State} {L : Coordinates.Kinetic},
          s.OrbitSite b r v y N σ J R C₀ L →
          SheetInputs s b L r v σ N θ M D₀ J R f d₀ hβ

theorem SensorSetup.sheet_advance {u : ℝ} (h : SensorSetup W φ m B K u)
    (hcover : RestartCover W φ m B K) (hwidth : frozenWidth W φ m B zero_lt_one K ≤ m.C)
    (hsc : Alarm.Selection.Screens W φ m 2 B (crudePrice m+13))
    (hB : 0 < B) (family : Alarm.Family m)
    (hnorm : Collar.normalized m) (hT : TalentiSharpSobolev4) (hh : 103 < m.H)
    (hδ : q.δ ≤ β) (hβ : β ≤ 1/100000000)
    (hg : ∀ᶠ M in atTop, Nonempty (Gauge W φ m B M))
    {ξ : ℝ} (hξ : 0 < ξ) (hu₀ : ξ ≤ 1/100000)
    (hv : ∀ᶠ N in atTop, RareVolume N) :
    ∀ᶠ R in atTop, SheetRuns W φ m B R hβ → Batch.AdaptiveWindows W φ m B R ξ := by
  filter_upwards [h.ceiling_advance hcover hwidth hsc hB family hnorm hT hh hδ hβ hg hξ hu₀ hv,
    h.sheet_ceiling hcover hsc hB family hnorm hT hh hδ hβ hv] with R advance ht
  intro hc
  apply advance
  filter_upwards [hc,ht] with J hc ht
  intro C₀ hC₀ η hη
  obtain ⟨θ,hθ,hmin,hm⟩ := hc C₀ hC₀ (min η (1/5000000000)) (by positivity)
  obtain ⟨hη',hu⟩ := le_min_iff.mp hmin
  refine ⟨θ,hθ,hη',?_⟩
  filter_upwards [hm] with M hm
  intro c hc F hF T hT
  obtain ⟨G,hG⟩ := eventually_atTop.1 (ht θ hθ hu)
  obtain ⟨f,d₀,D₀,hf,hfc,hd,hD,hN⟩ := hm c hc F hF (max T G) (lt_max_of_lt_left hT)
  have ⟨hDT,hDG⟩ := max_le_iff.mp hD
  refine ⟨f,d₀,D₀,hf,hfc,hd,hDT,?_⟩
  filter_upwards [hN,hG D₀ hDG] with N hN hG
  intro A y r v σ s b L site
  exact hG site (hN site)

end Board
end Gauge
end Critical.Shield.Method.Vary
