import Critical.TransitBoardTrial
import Critical.TransitBoardPairs
import Critical.TransitBoardAxes
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance boardChainFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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


open FreeSum
open Cubic.Feed.Scalar (markPrice)

def TrialTests (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (m : Method q.setup) (B R : ℝ)
    (hβ : β ≤ 1/100000000) : Prop :=
  ∀ᶠ J in atTop, ∀ θ : ℝ, 0 < θ → θ ≤ 1/5000000000 →
    ∀ᶠ M in atTop, ∀ᶠ D₀ in atTop, ∀ᶠ N in atTop,
    ∀ {A u₀ r v σ C₀ f d₀ : ℝ} {s : Gauge W φ m B A}
      {b : ℝ → State} {L : Coordinates.Kinetic},
      TrialSite s b r v N σ J R C₀ u₀ L →
      CeilingTests s b L r v σ N θ M D₀ J R f d₀ hβ

/-- Probe, kinetic and covariance estimates uniform in the size of the safe set. -/
def TrialEstimates (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (m : Method q.setup) (B R : ℝ)
    (hβ : β ≤ 1/100000000) : Prop :=
  ∃ Z ≥ (1:ℝ), ∃ V ≥ (1:ℝ),
    ∀ᶠ J in atTop, ∀ θ : ℝ, 0 < θ → θ ≤ 1/5000000000 →
      ∃ f > (0:ℝ), f ≤ β/32 ∧ ∃ d₀ ≥ (160:ℝ),
      ∀ᶠ A in atTop, PathInputs W φ m B J R f d₀ A A hβ ∧
        ∀ {u₀ r v σ S : ℝ} {s : Gauge W φ m B A}
          {b : ℝ → State} {L : Coordinates.Kinetic},
          TrialSite s b r v A σ J R 1 u₀ L →
          ∀ (h₀ : s.Room (-A,b r,0)) (p : FlatBoard h₀ θ S),
          let Y := readingVelocity (Tangent.Radii.radius A A θ 0) (b r).2.1
            (arcDirection b r v (σ • L))
          h₀.PathProbes (arcDirection b r v (σ • L)) (Tangent.Radii.radius A A θ 0) A σ f d₀ ∧
          (∀ i ≤ p.grid.part.count, ‖p.terminalRows.z i Y‖ ≤ Z*σ) ∧
          (∀ i < p.grid.part.count, |p.terminalRows.b i Y| ≤ V/A*σ)

theorem SensorSetup.trial_estimates {u : ℝ} (h : SensorSetup W φ m B K u)
    (hcover : RestartCover W φ m B K) (hwidth : frozenWidth W φ m B zero_lt_one K ≤ m.C)
    (hsc : Alarm.Selection.Screens W φ m 2 B (crudePrice m+13))
    (hB : 0 < B) (family : Alarm.Family m)
    (hnorm : Collar.normalized m) (hT : TalentiSharpSobolev4) (hh : 103 < m.H)
    (hδ : q.δ ≤ β) (hβ : β ≤ 1/100000000)
    (hg : ∀ᶠ M in atTop, Nonempty (Gauge W φ m B M))
    (hv : ∀ᶠ N in atTop, RareVolume N) :
    ∀ᶠ R in atTop, TrialTests W φ m B R hβ → TrialEstimates W φ m B R hβ := by
  obtain ⟨c,hc,hc',hf⟩ := h.trial_path hcover hwidth hsc hB family hnorm hT hh hδ hβ hg
  have ht := h.trial_ceiling hcover hsc hB family hnorm hT hh hδ hβ hg
  filter_upwards [ht,hf,eventually_ge_atTop (0:ℝ)] with R ht hf hR
  intro htest
  obtain ⟨U,hU,hw⟩ := uniform_scalar_controls W φ m family hB hT hβ hR
  obtain ⟨ξ,hξ⟩ := Meter.leading_bounds.exists
  obtain ⟨H,hH,hξH⟩ := (Meter.leading_bounds.and (eventually_ge_atTop (2*ξ/β))).exists
  have hh : 2*ξ ≤ β*H := by rw [mul_comm β H]; exact (div_le_iff₀ q.beta).mp hξH
  let Q := endCharge 1 R U
  refine ⟨max 1 (endPrice Q 2),le_max_left _ _,max 1 (endPrice Q (markPrice H)),le_max_left _ _,?_⟩
  unfold TrialTests at htest
  filter_upwards [ht,hf,hw,htest,path_inputs W φ m family hB hT hβ hR,
    eventually_ge_atTop (0:ℝ)] with J ht hf hw htest hpath hJ
  intro θ hθ hu
  obtain ⟨U',hU',hf⟩ := hf
  obtain ⟨M,ht,hf,htest⟩ := ((ht θ hθ hu).and ((hf θ hθ hu).and (htest θ hθ hu))).exists
  obtain ⟨D₀,ht,htest,hD⟩ := (ht.and (htest.and (eventually_gt_atTop (0:ℝ)))).exists
  obtain ⟨F,hF,hf⟩ := hf D₀ hD
  obtain ⟨H',hf⟩ := (hf 1 zero_le_one).exists
  refine ⟨c,hc,hc',F,hF,?_⟩
  have hF' : 0 ≤ F := by linarith only [hF]
  filter_upwards [ht,htest,hf c F hc le_rfl le_rfl,hpath c hc hc' F hF',
    hw 1 zero_le_one c hc hc' F hF',hv,
    pair_thresholds (le_refl (1:ℝ)) hθ (hu.trans (by norm_num)) q.beta 1 Q H J R,
    Cubic.Feed.Scalar.RotatingSize.eventually H (scalarFactor_large 1 R U)
      (by norm_num : (0:ℝ) ≤ 106)] with A ht htest hf hpath hw hv hth hsize
  have hp := hpath A le_rfl
  refine ⟨hp,?_⟩
  intro u₀ r v σ S s b L site h₀ p Y
  have hprob := hf site (ht hv site (htest site)) h₀
  obtain ⟨hz,hb⟩ := p.spinning_axes p.grid.fit hβ hp (hth A le_rfl)
    site.interior site.safe site.free site.size (hw A le_rfl hp) hsize
    site.positive site.unit site.mass site.slope hJ hR hc zero_le_one
    (le_refl (0:ℝ)) (by norm_num) hξ hH hh site.terminal hprob
  refine ⟨hprob,?_,?_⟩
  · intro i hi
    exact (hz i hi).trans (mul_le_mul_of_nonneg_right (le_max_right _ _) site.positive.le)
  · intro i hi
    have hh := hb i hi
    rw [abs_div,abs_of_pos site.positive,div_le_iff₀ site.positive] at hh
    exact hh.trans (mul_le_mul_of_nonneg_right
      (div_le_div_of_nonneg_right (le_max_right _ _) s.pos.le) site.positive.le)

end Board
end Gauge
end Critical.Shield.Method.Vary
