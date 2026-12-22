import Critical.TransitArcScalarSheetInterior
import Critical.AnnulusFreeTerminalActualAxis
import Critical.TangentDuoSpinLocalized
import Critical.AnnulusPowerKernel

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance arcReadingLimitInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 1300000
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


/-- Both sample estimates follow at every rescaled direction after bounding
the uncut readings once at the common upper price. -/
theorem SensorSetup.reading_advance {u : ℝ} (h : SensorSetup W φ m B K u)
    (hcover : RestartCover W φ m B K) (hwidth : frozenWidth W φ m B zero_lt_one K ≤ m.C)
    (hsc : Alarm.Selection.Screens W φ m 2 B (crudePrice m+13))
    (hB : 0 < B) (family : Alarm.Family m)
    (hnorm : Collar.normalized m) (hT : TalentiSharpSobolev4) (hh : 103 < m.H)
    (hδ : q.δ ≤ β) (hβ : β ≤ 1/100000000)
    (hg : ∀ᶠ M in atTop, Nonempty (Gauge W φ m B M))
    {ξ : ℝ} (hξ : 0 < ξ) (hu₀ : ξ ≤ 1/100000)
    (hv : ∀ᶠ N in atTop, RareVolume N) :
    ∀ᶠ R in atTop,
    (∀ᶠ J in atTop, ∀ θ : ℝ, 0 < θ → θ ≤ 1/5000000000 →
      ∀ᶠ M in atTop, ∀ᶠ D₀ in atTop, ∀ᶠ N in atTop,
        ∀ {A y r v σ C₀ f d₀ : ℝ} {s : Gauge W φ m B A}
          {b : ℝ → State} {L : Coordinates.Kinetic},
          s.OrbitSite b r v y N σ J R C₀ L →
          ReadingCeiling s b L r v σ N θ M D₀ J R f d₀ hβ) →
    Batch.AdaptiveWindows W φ m B R ξ := by
  obtain ⟨hgrad,hpat⟩ := h.terminal_samples16 hB family hT hh hδ hβ
  have hd : DecisionJets W φ m B := sensor_jets W φ m B
  filter_upwards [h.sheet_advance hcover hwidth hsc hB family hnorm hT hh hδ hβ hg hξ hu₀ hv,
    h.sheet_inputs hcover hsc hB family hT hh hδ hβ hg hd hpat,
    h.spin_actual_axis hcover hsc hB family hnorm hT hh hδ hβ hg hd hgrad,
    h.spin_localized hcover hsc hB family hnorm hT hh hδ hβ hg hd hgrad] with R advance ht ha hl
  intro hc
  apply advance
  filter_upwards [ht,ha,hl,hc] with J ht ha hl hc
  intro C₀ _hC₀ η hη
  let θ := min η (1/5000000000)
  have hθ : 0 < θ := lt_min hη (by norm_num)
  have hu : θ ≤ 1/5000000000 := min_le_right _ _
  refine ⟨θ,hθ,min_le_left _ _,?_⟩
  filter_upwards [hc θ hθ hu] with M hc
  intro c hc' F _hF T _hT
  obtain ⟨D₀,hD,ht,ha,hl,hc⟩ := ((eventually_ge_atTop T).and
    ((ht θ hθ hu).and ((ha θ hθ hu).and ((hl θ hθ hu).and hc)))).exists
  refine ⟨c,F,D₀,hc',le_rfl,le_rfl,hD,?_⟩
  filter_upwards [ht,ha,hl,hc] with N ht ha hl hc
  have hi : InteriorChecks W φ m B N J R θ M D₀ := by
    intro A σ x s d p _hm hd hs hline hP hg hq hrun b r v L hσ hm hL hv e X he hbound _hf i h
    have hu' (k : ℕ) (hk : k < i) : p.terminalRows.D k X ≤ N^(1/50:ℝ)*σ :=
      hbound k (hk.trans h).le
    exact ⟨ha d p hd hs hline hP hg hq hrun (v:=v) (L:=L) hσ hm hL hv i h hu' he,
      hl d p hd hs hline hP hg hq hrun (v:=v) (L:=L) hσ hm hL hv i h hu' he⟩
  intro A y r v σ s b L site
  exact ht M hi site (hc site)

end Board
end Gauge
end Critical.Shield.Method.Vary
