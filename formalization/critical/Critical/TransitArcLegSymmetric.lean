import Critical.TransitArcLegSource
import Critical.AnnulusFactor

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace ComplexConjugate
local instance arcLegSymmetricInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 520000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {β N K B J : ℝ} {q : Plan β} {m : Method q.setup}
  {D : Set ℝ}
local notation "State" => Trajectory.Body
local notation "Input" => ℝ × State × State
open MeanPath
variable {L R A M y : ℝ} {w : Input} {s : Gauge W φ m B A} {j : ℕ}
open Tangent
namespace Gauge
local notation "ν₀" => (Seed.product P : Measure (ℕ → Ω))
local notation "e₀" => torusOperatorMode 1 (0:Grid 4)


namespace Shot

variable {g : Gauge W φ m B A} {U : (ℕ → Ω) → Operator}



open Lens.Annular LinearFlow.Meter Tangent.Cylindrical

namespace Source

variable {V R : (ℕ → Ω) → Operator} (c : Source g V)


theorem field_symm (h : ∀ z, Symmetric (V z)) (z : c.E) : Symmetric (c.field z) := by
  let S := {v | c.field (c.X v) = V v}
  have hd : Dense (c.X '' S) := c.shifts.dense c.measured c.value
  intro f g
  let T := {e : c.E | ⟪c.field e f,g⟫_ℂ = ⟪f,c.field e g⟫_ℂ}
  have ht : IsClosed T := isClosed_eq ((c.lip.continuous.clm_apply continuous_const).inner
    continuous_const) (continuous_const.inner (c.lip.continuous.clm_apply continuous_const))
  refine closure_minimal (s:=c.X '' S) ?_ ht (hd z)
  rintro _ ⟨u,hu,rfl⟩
  change c.field (c.X u) = V u at hu
  change ⟪c.field (c.X u) f,g⟫_ℂ = ⟪f,c.field (c.X u) g⟫_ℂ
  rw [hu,h u f g]

theorem response_symm (h : ∀ z, Symmetric (V z)) : ∀ᵐ z ∂ν₀, Symmetric (c.response z) := by
  filter_upwards [c.input.derivative] with z hz
  let u := c.inject (c.b.average c.ρ z)
  intro f g
  have he (r : ℝ) : Symmetric (Tangent.Cylindrical.trial c.field (c.X z) r u) := by
    intro x y
    rw [Tangent.Cylindrical.trial,ContinuousLinearMap.smul_apply,ContinuousLinearMap.smul_apply,
      ContinuousLinearMap.sub_apply,ContinuousLinearMap.sub_apply,← Complex.coe_smul,
      ← Complex.coe_smul,inner_smul_left,inner_smul_right,Complex.conj_ofReal,inner_sub_left,
      inner_sub_right,c.field_symm h _ x y,c.field_symm h _ x y]
  have hg := Complex.continuous_conj.continuousAt.tendsto.comp (hz u g f)
  have he' : Tendsto (fun r : ℝ => ⟪Tangent.Cylindrical.trial c.field (c.X z) r u f,g⟫_ℂ)
      (𝓝[≠] (0:ℝ)) (𝓝 ⟪f,c.response z g⟫_ℂ) := by
    rw [show ⟪f,c.response z g⟫_ℂ = conj ⟪c.response z g,f⟫_ℂ by rw [inner_conj_symm]]
    refine hg.congr' (.of_forall fun r => ?_)
    rw [Function.comp_apply,inner_conj_symm]
    exact (he r f g).symm
  exact tendsto_nhds_unique (hz u f g) he'

end Source
end Shot
end Gauge
end Critical.Shield.Method.Vary
