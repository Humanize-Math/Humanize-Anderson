import PaperAlignment.WaveAverageTest

/-! A centered stationary field with a finite fourth absolute spatial mass. -/
noncomputable section
namespace Critical.Waves
namespace Kernel
open PAM4D FixedMass MeasureTheory Filter Stay.Source.EndpointKernel
open scoped FixedMass ComplexConjugate InnerProductSpace
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 960000

open Trajectory.FirstContact.Contact
local instance : IsProbabilityMeasure (volume : Measure UnitTorus) :=
  ⟨by rw [torusVolume4]; norm_num⟩
local notation "νₑ" => endpointVolume
local notation "ρ₂" => (endpointVolume.prod endpointVolume)
variable {Ω : Type*} [MeasurableSpace Ω] {Q : ProbabilityMeasure Ω}
  {V : Ω → Edge → ℂ} {n : ℕ}
local notation "μ" => (Q : Measure Ω)

structure Field (Q : ProbabilityMeasure Ω) (V : Ω → Edge → ℂ) : Prop where
  stationary : StationaryField Q V
  measured : Measurable (Function.uncurry V)
  space : ∀ ω, Integrable (V ω) νₑ
  fourth : Integrable (fun ω => (mass νₑ V ω)^4) (Q : Measure Ω)
  centered : ∀ p, (∫ ω, V ω p ∂(Q : Measure Ω)) = 0

variable (h : Field Q V)
include h
theorem Field.regular : Regular νₑ Q V := Regular.of_fourth h.measured h.space h.fourth

theorem Field.mass_L4 : MemLp (mass νₑ V) 4 μ := by
  have hh : Measurable (mass νₑ V) :=
    (h.measured.norm.stronglyMeasurable.integral_prod_right' (ν := νₑ)).measurable
  apply (memLp_norm_rpow_iff hh.aestronglyMeasurable
    (by norm_num : (4:ENNReal) ≠ 0) (by norm_num)).mp
  rw [div_eq_mul_inv,ENNReal.mul_inv_cancel (by norm_num) (by norm_num)]
  apply memLp_one_iff_integrable.mpr
  apply h.fourth.congr
  filter_upwards with ω
  rw [show (4:ENNReal).toReal = (4:ℝ) by norm_num,Real.norm_of_nonneg
      (show 0 ≤ mass νₑ V ω from integral_nonneg fun _ => norm_nonneg _)]
  exact (show (mass νₑ V ω)^4 = (mass νₑ V ω)^(4:ℝ) from by
    rw [show (4:ℝ) = ((4:ℕ):ℝ) by norm_num,Real.rpow_natCast])

theorem Field.both : Integrable (Function.uncurry V) ((μ).prod νₑ) :=
  (integrable_prod_iff h.measured.aestronglyMeasurable).mpr ⟨.of_forall h.space,
    h.mass_L4.integrable (by norm_num)⟩

variable {X Y : Ω → ℝ} {a : Edge → ℂ} {A : ℝ} {k l : WaveIndex n} {u v : ℝ}

theorem Field.zero (hX : Represents νₑ V X a) (hm : Measurable a)
    (hb : ∀ p, ‖a p‖ ≤ A) : (∫ ω, X ω ∂μ) = 0 := by
  apply Complex.ofReal_injective
  rw [← integral_complex_ofReal]
  simp_rw [hX _,swap hm hb h.both,h.centered,mul_zero,integral_zero,Complex.ofReal_zero]

theorem Field.four (hX : Represents νₑ V X a) (hm : Measurable a)
    (hb : ∀ p, ‖a p‖ ≤ A) (ha : 0 ≤ A) : MemLp X 4 μ := by
  have hf : Measurable (fun ω => ∫ p, a p * V ω p ∂νₑ) :=
    (((hm.comp measurable_snd).mul h.measured).stronglyMeasurable.integral_prod_right'
      (ν := νₑ)).measurable
  have hg : Measurable X := by
    have hh := Complex.continuous_re.measurable.comp hf
    have he : X = Complex.re ∘ (fun ω => ∫ p, a p * V ω p ∂νₑ) :=
      funext fun ω => congrArg Complex.re (hX ω)
    rw [he]
    exact hh
  apply (h.mass_L4.const_mul A).mono' hg.aestronglyMeasurable
  filter_upwards with ω
  rw [← Complex.norm_real,hX ω,mul_comm]
  exact integral_estimate hm hb ha (h.space ω) le_rfl

theorem Field.cumulant {C : ℝ} (hC : connectedPrice Q V ≤ C)
    (hX : Represents νₑ V X (legTest k u)) (hY : Represents νₑ V Y (legTest l v))
    (hu : |u| ≤ 2) (hv : |v| ≤ 2) :
    |fourthPair μ X Y| ≤ C * 4^4 := by
  have hm := (leg_cont k u).measurable
  have hn := (leg_cont l v).measurable
  have hh := h.regular
  have ht := fourth_test hh (h.zero hX hm (leg_price k hu))
    (h.zero hY hn (leg_price l hv)) hX hY hm hn (leg_price k hu) (leg_price l hv)
  have hi : Integrable (truncated Q V) ((ρ₂).prod ρ₂) :=
    ((hh.raw.integral_prod_right.sub hh.own.integral_prod_right).sub
      hh.first.integral_prod_right).sub hh.second.integral_prod_right
  have he : Measurable (Stay.Source.EndpointKernel.four
      (legTest k u) (legTest k u) (legTest l v) (legTest l v)) :=
    (Complex.continuous_conj.measurable.comp
      ((hm.comp (measurable_fst.comp measurable_fst)).mul
      (hm.comp (measurable_snd.comp measurable_fst)))).mul
      ((hn.comp (measurable_fst.comp measurable_snd)).mul
      (hn.comp (measurable_snd.comp measurable_snd)))
  rw [← Real.norm_eq_abs,← Complex.norm_real,ht]
  refine integral_estimate he ?_ (by norm_num) hi
    ((h.stationary.fourth hh).trans_le hC)
  intro z
  simp only [Stay.Source.EndpointKernel.four,norm_mul,Complex.norm_conj]
  rw [show (4:ℝ)^4 = (4*4)*(4*4) by norm_num]
  exact mul_le_mul
    (mul_le_mul (leg_price k hu _) (leg_price k hu _) (norm_nonneg _) (by norm_num))
    (mul_le_mul (leg_price l hv _) (leg_price l hv _) (norm_nonneg _) (by norm_num))
    (mul_nonneg (norm_nonneg _) (norm_nonneg _)) (by norm_num)

end Kernel
end Critical.Waves
end
