import PaperAlignment.PowerLensPrefixBase
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance pcLensPrefixProjectionFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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
open Alarm.OffBall Tangent.Even
set_option Elab.async false

open scoped ProbabilityTheory

theorem prefix_cond_projection {α : Type} {I K : MeasurableSpace α} [mα : MeasurableSpace α] {μ : Measure α}
    [IsProbabilityMeasure μ] (hi : I ≤ K) (hk : K ≤ mα)
    {U : α × α → α} (hu : MeasurePreserving U (μ.prod μ) μ)
    (ht : ∀ t, @Measurable α α I K (fun x => U (x,t)))
    (hf : ∀ Z : α → ℂ, Measurable[I] Z → ∀ u, Z (U u) = Z u.1)
    {X : α → ℂ} (hX : Integrable X μ)
    (he : ∀ᵐ z ∂μ.prod μ, X (U z) = X z.1) :
    μ[X | I] =ᵐ[μ] μ[X | K] := by
  let Z := μ[X | I]
  have hi' := hi.trans hk
  have hZ : Integrable Z μ := integrable_condExp
  have hm : StronglyMeasurable[I] Z := stronglyMeasurable_condExp
  refine ae_eq_condExp_of_forall_setIntegral_eq (f:=X) (g:=Z) hk hX
    (fun _ _ _ => hZ.integrableOn) ?_ (hm.mono hi).aestronglyMeasurable
  intro S hS _
  let B (t : α) := (fun x => U (x,t)) ⁻¹' S
  have hb (t) : MeasurableSet[I] (B t) := ht t hS
  have hp {Y : α → ℂ} (hy : Integrable Y μ)
      (hey : ∀ᵐ z ∂μ.prod μ, Y (U z) = Y z.1) :
      (∫ x in S, Y x ∂μ) = ∫ t, ∫ x in B t, Y x ∂μ ∂μ := by
    have hh := hy.indicator (hk _ hS)
    have h₁ := (hu.integrable_comp hh.aestronglyMeasurable).mpr hh
    have h₂ := integral_map hu.measurable.aemeasurable
      (show AEStronglyMeasurable (S.indicator Y) ((μ.prod μ).map U) by rw [hu.map_eq];exact hh.1)
    rw [hu.map_eq] at h₂
    have h₃ : (S.indicator Y ∘ U) =ᵐ[μ.prod μ] (fun z => (B z.2).indicator Y z.1) := by
      filter_upwards [hey] with z hz
      by_cases hs : U z ∈ S
      · rw [Function.comp_apply,Set.indicator_of_mem hs,Set.indicator_of_mem
          (show z.1 ∈ B z.2 from hs),hz]
      · rw [Function.comp_apply,Set.indicator_of_not_mem hs,Set.indicator_of_not_mem
          (show z.1 ∉ B z.2 from hs)]
    rw [←integral_indicator (hk _ hS)]
    refine h₂.trans ((integral_congr_ae h₃).trans ?_)
    rw [integral_prod_symm _ (h₁.congr h₃)]
    exact integral_congr_ae (.of_forall fun t => integral_indicator (hi' _ (hb t)))
  rw [hp hZ (.of_forall (hf Z hm.measurable)),hp hX he]
  exact integral_congr_ae (.of_forall fun t => setIntegral_condExp hi' hX (hb t))

end Board
end Gauge
end Critical.Shield.Method.Vary
end
