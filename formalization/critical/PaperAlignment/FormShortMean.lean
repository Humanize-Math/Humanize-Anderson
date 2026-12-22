import Critical.ContactSurveyTest
import PaperAlignment.FormShortTensor

/-! The stationary mean is bounded after smoothing at the short heat time. -/
noncomputable section
namespace Critical.Trajectory.FirstContact.Contact.HeatBudget
open PAM4D FixedMass MeasureTheory Modes Readout Shield.Alarm.Mass Shield.Alarm.Mass.Force
open scoped FixedMass InnerProductSpace ComplexConjugate
local instance thinShortMean1Fact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
local instance : TopologicalSpace.SeparableSpace UnitTorusL2 := separableSpace_unitTorusL2
local instance : IsProbabilityMeasure (volume : Measure UnitTorus) :=
  ⟨by rw [torusVolume4]; norm_num⟩
open Critical.Shield
set_option maxHeartbeats 1500000
variable [ζ₀ : PrefixWidth]
local notation "σₕ" => ζ₀.σ

local notation "ν" => (volume : Measure UnitTorus)
local notation "ρ" => (Measure.prod (volume : Measure UnitTorus) (volume : Measure UnitTorus))
variable {Z : Type} [MeasurableSpace Z] {V : Z → UnitTorusOperator}
  (μ : Measure Z) [IsProbabilityMeasure μ] {x : ℝ}

namespace Controlled
variable (h : Controlled V)
include h


theorem avg_bound_σ (hs : Stationary_σ μ V x) :
    ∃ U : UnitTorusOperator, (∀ f g, ⟪f,U g⟫_ℂ = ∫ z, ⟪f,V z g⟫_ℂ ∂μ) ∧
      ‖torusFourierHeat _ (short_time x).le * U * torusFourierHeat _ (short_time x).le‖ ≤
        ∫ z, ‖tensor_σ (I := Fin 1) μ V x z‖ := by
  obtain ⟨U,hU⟩ := h.avg_exists μ
  have he (z : Ends (Fin 1)) :
      physicalHeatSmoothedKernel (short_time x) U (z (0,false),z (0,true)) = tensor_σ μ V x z := by
    rw [tensor_σ,physicalHeatCumulant,uvOrderedCumulant_fin_one]
    exact hU _ _
  have ht (a p q : UnitTorus) : physicalHeatSmoothedKernel (short_time x) U (p+a,q+a) =
      physicalHeatSmoothedKernel (short_time x) U (p,q) := by
    let z : Ends (Fin 1) := fun i => if i.2 then q else p
    exact (he (fun i => z i+a)).trans ((hs 1 a z).trans (he z).symm)
  refine ⟨U,hU,(stationary_op (short_time x) U ht).trans_eq ?_⟩
  rw [← first_eq_σ]
  exact integral_congr_ae (.of_forall fun z => congrArg norm (hU _ _))

end Controlled

theorem Controlled.test_mean_σ (h : Controlled V) (hs : Stationary_σ μ V x)
    {t : ℝ} (ht : 0 ≤ t) (hx : σₕ * radiusTime x ≤ t) (f g : UnitTorusL2) :
    let T := torusFourierHeat (L := 1) t ht
    |∫ z, (⟪T f,V z (T g)⟫_ℂ).re ∂μ| ≤ (∫ z, ‖tensor_σ (I := Fin 1) μ V x z‖) * ‖f‖ * ‖g‖ := by
  intro T
  obtain ⟨U,hU,hb⟩ := h.avg_bound_σ μ hs
  let S := torusFourierHeat (L := 1) _ (short_time x).le
  let H := torusFourierHeat (L := 1) _ (sub_nonneg.mpr hx)
  have he (v : UnitTorusL2) : T v = S (H v) := by
    unfold T S H
    rw [torusFourierHeat_unit_add_apply]
    exact (show ∀ u (hu : 0 ≤ u), t = u → torusFourierHeat t ht v =
      torusFourierHeat u hu v from fun _ _ e => by subst t; rfl) _ _ (by ring)
  have hn (v) : ‖H v‖ ≤ ‖v‖ :=
    (H.le_opNorm v).trans (mul_le_of_le_one_left (norm_nonneg _) (torusFourierHeat_norm_le _ _))
  obtain ⟨A,hA⟩ := h.measured (T f) (T g)
  have hi : Integrable (fun z => ⟪T f,V z (T g)⟫_ℂ) μ :=
    (integrable_const A).mono' hA.meas.aestronglyMeasurable (.of_forall hA.size)
  rw [show (∫ z, (⟪T f,V z (T g)⟫_ℂ).re ∂μ) = (∫ z, ⟪T f,V z (T g)⟫_ℂ ∂μ).re from integral_re hi,← hU,he,he]
  unfold S
  rw [torusFourierHeat_inner_symmetric]
  change |(⟪H f,(S*U*S) (H g)⟫_ℂ).re| ≤ _
  refine (Complex.abs_re_le_norm _).trans ((norm_inner_le_norm _ _).trans ?_)
  rw [mul_comm _ ‖f‖,mul_assoc ‖f‖]
  have h₀ : 0 ≤ ∫ z, ‖tensor_σ (I := Fin 1) μ V x z‖ := integral_nonneg (fun _ => norm_nonneg _)
  exact mul_le_mul (hn f) (((S*U*S).le_opNorm _).trans
    (mul_le_mul hb (hn g) (norm_nonneg _) h₀)) (norm_nonneg _) (norm_nonneg _)

end Critical.Trajectory.FirstContact.Contact.HeatBudget
