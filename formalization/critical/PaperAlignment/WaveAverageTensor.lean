import PaperAlignment.WaveAverage
import Critical.ContactStationaryAnchor

/-! Fubini for arbitrary bounded tests of the existing endpoint kernel.
The tensor swaps follow the construction in Critical.StayAnchored. -/
noncomputable section
namespace Critical.Waves
namespace Kernel
open PAM4D FixedMass MeasureTheory Filter Stay.Source.EndpointKernel
open scoped FixedMass ComplexConjugate InnerProductSpace
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 960000

variable {ν : Measure Edge}
theorem two_tensor [SFinite ν] (f h r s : Edge → ℂ) :
    (∫ z, two f h z * two r s z ∂ν.prod ν) =
    conj (∫ z, f z * r z ∂ν) * (∫ z, h z * s z ∂ν) := by
  rw [← integral_conj,← integral_prod_mul]
  apply integral_congr_ae
  filter_upwards with z
  simp only [two,map_mul]
  ring

theorem four_tensor [SFinite ν] (f h r s u v w y : Edge → ℂ) :
    (∫ z, four f h r s z * four u v w y z ∂(ν.prod ν).prod (ν.prod ν)) =
    conj ((∫ z, f z * u z ∂ν) * (∫ z, h z * v z ∂ν)) *
      ((∫ z, r z * w z ∂ν) * (∫ z, s z * y z ∂ν)) := by
  rw [← integral_prod_mul (μ := ν) (ν := ν),← integral_prod_mul (μ := ν) (ν := ν),
    ← integral_conj,← integral_prod_mul]
  apply integral_congr_ae
  filter_upwards with z
  simp only [four,map_mul]
  ring

section Fubini

variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
  {μ : Measure X} {ρ : Measure Y} [SFinite μ] [SFinite ρ]
  {m : Y → ℂ} {U : X → Y → ℂ} {H : ℝ}

theorem swap (hm : Measurable m) (hb : ∀ y, ‖m y‖ ≤ H)
    (hu : Integrable (Function.uncurry U) (μ.prod ρ)) :
    (∫ x, ∫ y, m y * U x y ∂ρ ∂μ) = ∫ y, m y * (∫ x, U x y ∂μ) ∂ρ := by
  have hi : Integrable (Function.uncurry (fun x y => m y * U x y)) (μ.prod ρ) := by
    refine (hu.norm.const_mul H).mono'
      (((hm.comp measurable_snd).aestronglyMeasurable.mul hu.1)) ?_
    filter_upwards with z
    change ‖m z.2 * U z.1 z.2‖ ≤ H*‖U z.1 z.2‖
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_right (hb z.2) (norm_nonneg _)
  rw [integral_integral_swap hi]
  simp_rw [integral_const_mul]

omit [SFinite ρ] in
theorem weighted {F : Y → ℂ} (hm : Measurable m)
    (hb : ∀ y, ‖m y‖ ≤ H) (hf : Integrable F ρ) :
    Integrable (fun y => m y * F y) ρ := by
  refine (hf.norm.const_mul H).mono' (hm.aestronglyMeasurable.mul hf.1)
    (.of_forall fun y => ?_)
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_right (hb y) (norm_nonneg _)

omit [SFinite ρ] in
theorem integral_estimate {C : ℝ} {F : Y → ℂ} (hm : Measurable m)
    (hb : ∀ y, ‖m y‖ ≤ H) (hp : 0 ≤ H) (hf : Integrable F ρ)
    (hc : (∫ y, ‖F y‖ ∂ρ) ≤ C) :
    ‖∫ y, m y * F y ∂ρ‖ ≤ C*H := by
  have hi := weighted hm hb hf
  refine (norm_integral_le_integral_norm _).trans
    ((integral_mono hi.norm (hf.norm.const_mul H) (fun y => ?_)).trans ?_)
  · rw [norm_mul]
    exact mul_le_mul_of_nonneg_right (hb y) (norm_nonneg _)
  · rw [integral_const_mul,mul_comm C]
    exact mul_le_mul_of_nonneg_left hc hp

end Fubini

variable {Ω : Type*} [MeasurableSpace Ω] {Q : ProbabilityMeasure Ω}
  {ν : Measure Edge} [IsFiniteMeasure ν] {V : Ω → Edge → ℂ}
local notation "μ" => (Q : Measure Ω)
local notation "ρ" => Measure.prod (Measure.prod ν ν) (Measure.prod ν ν)

theorem fourth_integral (hi : Stay.Source.EndpointKernel.Regular ν Q V)
    {m : Four → ℂ} {H : ℝ} (hm : Measurable m) (hb : ∀ z, ‖m z‖ ≤ H) :
    (∫ z, m z * truncated Q V z ∂ρ) =
    (∫ x, ∫ z, m z * Stay.Source.EndpointKernel.diagonal V x z ∂ρ ∂μ) -
    (∫ x, ∫ z, m z * direct V x z ∂ρ ∂(μ).prod μ) -
    (∫ x, ∫ z, m z * parallel V x z ∂ρ ∂(μ).prod μ) -
    (∫ x, ∫ z, m z * reversePair V x z ∂ρ ∂(μ).prod μ) := by
  have h₀ := weighted hm hb hi.raw.integral_prod_right
  have h₁ := weighted hm hb hi.own.integral_prod_right
  have h₂ := weighted hm hb hi.first.integral_prod_right
  have h₃ := weighted hm hb hi.second.integral_prod_right
  simp only [truncated,mul_sub]
  rw [swap hm hb hi.raw,swap hm hb hi.own,swap hm hb hi.first,
    swap hm hb hi.second]
  refine (integral_sub ((h₀.sub h₁).sub h₂) h₃).trans ?_
  refine congrArg₂ (· - ·) ((integral_sub (h₀.sub h₁) h₂).trans ?_) rfl
  exact congrArg₂ (· - ·) (integral_sub h₀ h₁) rfl



end Kernel
end Critical.Waves
end
