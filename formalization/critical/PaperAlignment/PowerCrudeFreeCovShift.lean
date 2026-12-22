import PaperAlignment.PowerCrudeFreePhysicalPeak
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance pcFreeCovShiftFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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

private theorem integral_cov_shift {Z : Type} [MeasurableSpace Z] {μ : Measure Z}
    [IsProbabilityMeasure μ] {V F : Z → ℝ} (hv : Integrable V μ) (hf : Integrable F μ)
    (hz : ∫ z, F z ∂μ = 0) (hfv : Integrable (fun z => F z * V z) μ) (c : ℝ) :
    Integrable (fun z => (F z + c)*(V z - ∫ b, V b ∂μ)) μ ∧
    (∫ z, (F z + c)*(V z - ∫ b, V b ∂μ) ∂μ) = ∫ z, F z*V z ∂μ := by
  let m := ∫ b, V b ∂μ
  have he : (fun z => (F z + c)*(V z - m)) =
      fun z => F z * V z - F z * m + c * (V z - m) := by funext z; ring
  change Integrable (fun z => (F z + c)*(V z - m)) μ ∧
    (∫ z, (F z + c)*(V z - m) ∂μ) = _
  rw [he]
  have hw : Integrable (fun z => V z - m) μ := hv.sub (integrable_const m)
  have hf' : Integrable (fun z => F z * V z - F z * m) μ := hfv.sub (hf.mul_const m)
  have he' : (∫ z, V z - m ∂μ) = 0 := by
    rw [integral_sub hv (integrable_const _),integral_const]
    simp [m]
  refine ⟨(hfv.sub (hf.mul_const m)).add (hw.const_mul _),?_⟩
  rw [integral_add hf' (hw.const_mul c),
    integral_sub hfv (hf.mul_const m),integral_mul_const,integral_const_mul,
    hz,he',zero_mul,mul_zero,sub_zero,add_zero]

theorem covariance_shift {Z : Type} [MeasurableSpace Z] {μ : Measure Z}
    [IsProbabilityMeasure μ] {V F Q Z₀ : Z → ℝ} {M B : ℝ} {G : Set Z} (hg : MeasurableSet G)
    (hm : 0 ≤ M) (hv : Measurable V) (hu : ∀ z, ‖V z‖ ≤ M)
    (hf : Integrable F μ) (hz : ∫ z, F z ∂μ = 0) (hfv : Integrable (fun z => F z * V z) μ)
    (hq : AEStronglyMeasurable Q μ) (hs : Capped μ 256 Z₀ B)
    (c : ℝ) (he : ∀ z, Q z - (F z + c) = Gᶜ.indicator Z₀ z) :
    |(∫ z, Q z * (V z - ∫ t, V t ∂μ) ∂μ) - ∫ z, F z * V z ∂μ| ≤
      Real.sqrt (μ.real Gᶜ)*(2*M*B) := by
  let m := ∫ t, V t ∂μ
  have hvi : Integrable V μ := (integrable_const M).mono' hv.aestronglyMeasurable
    (.of_forall hu)
  have hvm : ‖m‖ ≤ M := by
    refine (norm_integral_le_integral_norm _).trans ?_
    simpa using integral_mono_ae hvi.norm (integrable_const M) (.of_forall hu)
  let R := fun z => Q z - (F z + c)
  have hr : Capped μ 256 R B := by
    refine hs.major (.of_forall fun z => ?_)
    unfold R
    rw [he]
    by_cases h : z ∈ Gᶜ
    · rw [indicator_of_mem h]
    rw [indicator_of_not_mem h,norm_zero]
    exact norm_nonneg _
  let Y := fun z => R z * (V z - m)
  have hy : Bound μ 128 Y (2*M*B) := by
    refine ((hr.weighted (by positivity : 0 ≤ 2*M) ?_).bound
      (show AEStronglyMeasurable Y μ from
        (hq.sub (hf.1.add aestronglyMeasurable_const)).mul
          (hv.aestronglyMeasurable.sub aestronglyMeasurable_const))).limit (by decide)
    refine .of_forall fun z => ?_
    unfold Y
    rw [norm_mul,mul_comm]
    exact mul_le_mul_of_nonneg_right ((norm_sub_le _ _).trans
      ((add_le_add (hu z) hvm).trans_eq (two_mul M).symm)) (norm_nonneg _)
  have hY : (∫ z, Y z ∂μ) = ∫ z in Gᶜ, Y z ∂μ := by
    rw [←integral_indicator hg.compl]
    suffices Y = Gᶜ.indicator Y by rw [←this]
    funext z
    by_cases h : z ∈ Gᶜ
    · rw [indicator_of_mem h]
    rw [indicator_of_not_mem h]
    unfold Y R
    rw [he,indicator_of_not_mem h,zero_mul]
  obtain ⟨hi,h₁⟩ := integral_cov_shift hvi hf hz hfv c
  have hu' : (fun z => Q z * (V z - m)) = fun z => Y z + (F z + c)*(V z - m) := by
    funext z
    unfold Y R
    ring
  change |(∫ z, Q z * (V z - m) ∂μ) - _| ≤ _
  rw [hu',integral_add (hy.integral (by decide)) hi,h₁,add_sub_cancel_right,hY,←Real.norm_eq_abs]
  exact hy.event_mean _

end Board
end Gauge
end Critical.Shield.Method.Vary
end
