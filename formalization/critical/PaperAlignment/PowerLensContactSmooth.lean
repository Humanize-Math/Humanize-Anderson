import PaperAlignment.PowerLensContactIntegral
import PaperAlignment.PowerLensContactLaw
import PaperAlignment.EarlierBriefLocalAt

/-! The row used in the actual earlier-boundary integral, with its event
    retained during the deterministic averaging. -/
noncomputable section

namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance ulLensContactSmooth : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 2100000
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
open Tangent.Match Even
local notation "Op" => UnitTorusOperator
local notation "PT" => UnitTorus × UnitTorus
variable {k p : ℕ} {t H c : ℝ} {X : TangentV}


open Shot Even.Pieces
local notation "rad" => Tangent.Radii.radius N A θ



set_option Elab.async false
variable {σ : ℝ} (hσ : 0 < σ)

local notation "μ₀" => (volume : Measure UnitTorus)
local notation "ν₂" => (Measure.prod μ₀ μ₀)
attribute [local fun_prop] continuous_physicalHeatVector
variable {i : ℕ} {S : Set (ℕ → Ω)}

theorem contact_integrated_row (hi : i ≤ endIndex) (X : TangentV) (hs : MeasurableSet S)
    (hb : ∀ p : PT, Bound ν₀ 128 (S.indicator (d.briefWarmEntry hσ hi X p)) H)
    {w₀ : PT → ℝ} (hw : ∀ u, 0 ≤ w₀ u) (hm : Measurable w₀) (hwi : Integrable w₀ ν₂) :
    Bound ν₀ 128 (S.indicator (fun z => ∫ u, w₀ u * ‖d.briefWarmEntry hσ hi X u z‖ ∂ν₂))
      ((∫ u, w₀ u ∂ν₂)*H) := by
  let e := s.scheduled d.fit d.small hi
  let a := (h₀).contact e.bound e.arc
  let T := d.runningRow hi X e.bound e.arc
  let V (z : ℕ → Ω) (p : PT) := ‖S.indicator (d.briefWarmEntry hσ hi X p) z‖
  have he : S.indicator (fun z => ∫ u, w₀ u * ‖d.briefWarmEntry hσ hi X u z‖ ∂ν₂) =
      fun z => ∫ u, w₀ u * V z u ∂ν₂ := by
    funext z
    by_cases hz : z ∈ S
    · simp [V,Set.indicator_of_mem hz]
    · simp [V,Set.indicator_of_not_mem hz]
  rw [he]
  refine contact_weighted (V:=V) (by decide) (hb (0,0)).pos hw hm hwi ?_ (fun p => (hb p).norm)
  intro π hπ
  have ht : AEStronglyMeasurable (fun z : (ℕ → Ω) × PT => T z.1) ((ν₀).prod π) :=
    (d.running_measured_global hi X e.bound e.arc).comp_quasiMeasurePreserving
      Measure.quasiMeasurePreserving_fst
  have hu : AEStronglyMeasurable (fun z : (ℕ → Ω) × PT => z.2) ((ν₀).prod π) :=
    measurable_snd.aestronglyMeasurable
  have hc : Continuous (fun z : Op × PT => Reading.shortReport a.positive hσ z.1 z.2) := by
    unfold Reading.shortReport physicalHeatSmoothedKernel
    fun_prop
  have h₁ := (hc.comp_aestronglyMeasurable (ht.prodMk hu)).indicator (measurable_fst hs)
  refine h₁.norm.congr (.of_forall fun z => ?_)
  dsimp only [V, Function.uncurry]
  by_cases hz : z.1 ∈ S
  · rw [Set.indicator_of_mem (show z ∈ Prod.fst ⁻¹' S from hz)]
    rw [Set.indicator_of_mem hz]
    rfl
  · rw [Set.indicator_of_not_mem (show z ∉ Prod.fst ⁻¹' S from hz)]
    rw [Set.indicator_of_not_mem hz]

end Board
end Gauge
end Critical.Shield.Method.Vary
end
