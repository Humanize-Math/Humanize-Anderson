import PaperAlignment.PowerLensContactResult
import PaperAlignment.EarlierNearWidth

/-! A function unchanged after the exterior refresh has a representative in the
    retained sigma algebra. The conditional estimate is applied at order 128. -/
noncomputable section
namespace Critical.Shield.Method.Vary.Gauge.Board
open PAM4D FixedMass MeasureTheory Filter Set Critical.Tangent.Even Critical.Tangent.Even.Pieces
open ProbabilityTheory
open scoped ENNReal ProbabilityTheory
set_option Elab.async false
set_option maxHeartbeats 1300000

variable {α G : Type} {m : MeasurableSpace α} [m₀ : MeasurableSpace α] [StandardBorelSpace α]
  [NormedAddCommGroup G] {μ : Measure α} [IsProbabilityMeasure μ] {a b A N Q : ℝ} {S : Set α}
  {V : α → G}

theorem contact_twin_factor (hm : m ≤ m₀) {Y : α → ℝ} (hi : Integrable Y μ)
    (ht : ∀ᵐ z ∂Twin.law μ hm, Y z.1 = Y z.2) : Y =ᵐ[μ] μ[Y|m] := by
  have hp : ∀ᵐ z ∂μ, ∀ᵐ y ∂Twin.kernel μ hm z, Y z = Y y :=
    Measure.ae_ae_of_ae_compProd ht
  filter_upwards [condExp_ae_eq_integral_condExpKernel hm hi,hp] with z hz ht
  rw [hz]
  change Y z = ∫ y, Y y ∂Twin.kernel μ hm z
  exact (by simp : Y z = ∫ _y, Y z ∂Twin.kernel μ hm z).trans (integral_congr_ae ht)

theorem contact_twin_condition (hm : m ≤ m₀) (hA : 0 < A) (hs : MeasurableSet S)
    (he : Cloud.SmallConclusion μ m S A N Q)
    (ht : ∀ᵐ z ∂Twin.law μ hm, V z.1 = V z.2)
    (ha : Bound μ 128 V a) (hb : Bound μ 256 V b) :
    Bound μ 128 (S.indicator V) (A^(-N/128)*a+Real.exp (-Q*A/256)*b) := by
  let Y := μ[(fun z => ‖V z‖)|m]
  have hy : (fun z => ‖V z‖) =ᵐ[μ] Y :=
    contact_twin_factor hm (ha.norm.integral (by decide)) (ht.mono fun _ hz => congrArg norm hz)
  have hy' : StronglyMeasurable[m] Y := stronglyMeasurable_condExp
  have h₁ : Bound μ 128 Y a :=
    ha.norm.major ((hy'.mono hm).aestronglyMeasurable)
      (hy.mono fun _ hz => (congrArg norm hz.symm).le)
  have h₂ : Bound μ 256 Y b :=
    hb.norm.major ((hy'.mono hm).aestronglyMeasurable)
      (hy.mono fun _ hz => (congrArg norm hz.symm).le)
  have h₃ := contact_conditional hA hs he hy'.norm.measurable h₁ h₂
  refine h₃.major (ha.measured.indicator hs) ?_
  filter_upwards [hy] with z hz
  change ‖V z‖ = Y z at hz
  by_cases h : z ∈ S
  · rw [indicator_of_mem h,indicator_of_mem h,←hz,Real.norm_of_nonneg (norm_nonneg _)]
  · rw [indicator_of_not_mem h,indicator_of_not_mem h,norm_zero,norm_zero]

end Critical.Shield.Method.Vary.Gauge.Board
end

