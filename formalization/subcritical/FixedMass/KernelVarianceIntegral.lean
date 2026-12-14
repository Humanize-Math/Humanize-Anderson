import Mathlib.Probability.Variance
import PAM4D.StochasticProductCumulant
import PAM4D.StochasticGaussianBlocks

/-! The second cumulant of a tested random kernel is the integral of
its two-point cumulant on the same underlying sample space. -/

open Filter Function MeasureTheory PAM4D ProbabilityTheory
open scoped BigOperators

noncomputable section
namespace FixedMass

variable {Ω D : Type*} [MeasurableSpace Ω] [MeasurableSpace D]

def kernelTwoPointCumulant (P : Measure Ω) (F : D → Ω → ℂ) (z : D × D) : ℂ :=
  uvOrderedCumulant P ![F z.1,F z.2]

theorem uvOrderedCumulant_congr_ae {V : Type*} [Fintype V] {P : Measure Ω}
    (F G : V → Ω → ℂ) (hFG : ∀ i, F i =ᵐ[P] G i) :
    uvOrderedCumulant P F = uvOrderedCumulant P G := by
  classical
  have hAll : ∀ᵐ p ∂P, ∀ i, F i p = G i p := ae_all_iff.mpr hFG
  unfold uvOrderedCumulant
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  congr 1
  refine Finset.prod_congr rfl fun b _ ↦ ?_
  exact integral_congr_ae (hAll.mono fun _ h ↦ Finset.prod_congr rfl fun i _ ↦ h i.1)

set_option maxHeartbeats 850000

theorem variance_integral_kernel_eq_tested_cumulant
    (P : Measure Ω) [IsProbabilityMeasure P] (ν : Measure D) [IsFiniteMeasure ν]
    (F : D → Ω → ℂ) (hF : Measurable (uncurry F)) (ψ : D → ℝ) (hψ : Measurable ψ)
    {M A : ℝ} (hA : 0 ≤ A) (hψB : ∀ z, ‖ψ z‖ ≤ A)
    (hBound : ∀ᵐ ω ∂P, ∀ z, ‖F z ω‖ ≤ M)
    (hReal : ∀ᵐ ω ∂P, ∀ z, ((F z ω).re : ℂ) = F z ω) :
    let Z (ω : Ω) := ∫ z, ψ z * (F z ω).re ∂ν
    (variance Z P : ℂ) = ∫ z : D × D,
      (ψ z.1 : ℂ) * (ψ z.2 : ℂ) * kernelTwoPointCumulant P F z ∂ν.prod ν := by
  classical
  intro Z
  let X (_ : Fin 2) (z : D) (ω : Ω) := (ψ z : ℂ) * F z ω
  have hX (i : Fin 2) : Measurable (uncurry (X i)) :=
    ((Complex.continuous_ofReal.measurable.comp hψ).comp measurable_fst).mul hF
  have hI (p : Setoid (Fin 2)) (b : Quotient p) :
      Integrable (fun z : (UVDependentBlock p b → D) × Ω ↦
        ∏ i : UVDependentBlock p b, X i.1 (z.1 i) z.2)
        ((Measure.pi (fun _ : UVDependentBlock p b ↦ ν)).prod P) := by
    have hMeas : Measurable (fun z : (UVDependentBlock p b → D) × Ω ↦
        ∏ i : UVDependentBlock p b, X i.1 (z.1 i) z.2) := by
      apply Finset.measurable_prod
      intro i _
      let π (z : (UVDependentBlock p b → D) × Ω) := (z.1 i,z.2)
      have hπ : Measurable π := ((measurable_pi_apply i).comp measurable_fst).prodMk measurable_snd
      exact (hX i.1).comp hπ
    refine (integrable_const ((A*M)^(Fintype.card (UVDependentBlock p b)))).mono'
      hMeas.aestronglyMeasurable ?_
    filter_upwards [Measure.quasiMeasurePreserving_snd.ae hBound] with z hz
    rw [norm_prod,← Finset.card_univ,← Finset.prod_const]
    apply Finset.prod_le_prod (fun _ _ ↦ norm_nonneg _)
    intro i _
    change ‖(ψ (z.1 i) : ℂ) * F (z.1 i) z.2‖ ≤ A*M
    rw [norm_mul,Complex.norm_real]
    exact mul_le_mul (hψB _) (hz _) (norm_nonneg _) hA
  have hZF : Measurable (fun z : D × Ω ↦ ψ z.1 * (F z.1 z.2).re) :=
    (hψ.comp measurable_fst).mul (Complex.continuous_re.measurable.comp hF)
  have hZMeas : Measurable Z := (hZF.stronglyMeasurable.integral_prod_left' (μ := ν)).measurable
  have hZ : MemLp Z 2 P := by
    refine MemLp.of_bound hZMeas.aestronglyMeasurable (A*M*ν.real Set.univ) ?_
    filter_upwards [hBound] with ω hω
    exact norm_integral_le_of_norm_le_const
      (ae_of_all _ fun z ↦ by
        rw [norm_mul,Real.norm_eq_abs ((F z ω).re)]
        exact mul_le_mul (hψB z) ((Complex.abs_re_le_norm _).trans (hω z)) (abs_nonneg _) hA)
  have hZEq (i : Fin 2) : (fun ω ↦ (Z ω : ℂ)) =ᵐ[P] fun ω ↦ ∫ z, X i z ω ∂ν := by
    filter_upwards [hReal] with ω hω
    change ((∫ z, ψ z * (F z ω).re ∂ν : ℝ) : ℂ) = ∫ z, (ψ z : ℂ) * F z ω ∂ν
    rw [← integral_complex_ofReal]
    exact integral_congr_ae (ae_of_all _ fun z ↦ by dsimp only; rw [Complex.ofReal_mul,hω z])
  have hVar : (variance Z P : ℂ) = uvOrderedCumulant P (fun i ω ↦ ∫ z, X i z ω ∂ν) := by
    rw [variance_def' hZ]
    change (((∫ ω, Z ω ^ 2 ∂P) - (∫ ω, Z ω ∂P) ^ 2 : ℝ) : ℂ) = _
    rw [← realTestedCumulant_two (P := P) Z,realTestedCumulant_ofReal (P := P) Z]
    exact uvOrderedCumulant_congr_ae (P := P)
      (fun _ : Fin 2 ↦ fun ω ↦ (Z ω : ℂ)) (fun i ω ↦ ∫ z, X i z ω ∂ν) hZEq
  rw [hVar,← uvOrderedCumulant_integral_product (P := P) (fun _ : Fin 2 ↦ ν) X hI]
  let E := MeasurableEquiv.piFinTwo (fun _ : Fin 2 ↦ D)
  have hE : MeasurePreserving E (Measure.pi (fun _ : Fin 2 ↦ ν)) (ν.prod ν) :=
    measurePreserving_piFinTwo (fun _ : Fin 2 ↦ ν)
  rw [← hE.integral_comp']
  apply integral_congr_ae
  refine ae_of_all _ fun z ↦ ?_
  change uvOrderedCumulant P (fun i ↦ X i (z i)) =
    (ψ (z 0) : ℂ) * (ψ (z 1) : ℂ) * kernelTwoPointCumulant P F (z 0,z 1)
  simp only [X,uvOrderedCumulant_mul_slots,Fin.prod_univ_two,kernelTwoPointCumulant]
  have hFun : (fun i : Fin 2 ↦ F (z i)) = ![F (z 0),F (z 1)] := by
    funext i
    fin_cases i <;> rfl
  rw [hFun]

theorem variance_le_weighted_volume_of_kernel_row_bound
    (P : Measure Ω) (ν : Measure D) [IsFiniteMeasure ν] (Z : Ω → ℝ)
    (C : D × D → ℂ) (hC : Integrable C (ν.prod ν))
    (ψ : D → ℝ) (hψ : Measurable ψ) {A B : ℝ} (hA : 0 ≤ A)
    (hψB : ∀ x, ‖ψ x‖ ≤ A)
    (hRow : ∀ᵐ x ∂ν, (∫ y, ‖C (x,y)‖ ∂ν) ≤ B)
    (hExact : (variance Z P : ℂ) =
      ∫ z : D × D, (ψ z.1 : ℂ) * (ψ z.2 : ℂ) * C z ∂ν.prod ν) :
    variance Z P ≤ (A*B) * ∫ x, ‖ψ x‖ ∂ν := by
  let F (z : D × D) := (ψ z.1 : ℂ) * (ψ z.2 : ℂ) * C z
  let G (z : D × D) := (‖ψ z.1‖ * A) * ‖C z‖
  have hψ₁ := (Complex.continuous_ofReal.measurable.comp hψ).comp
    (measurable_fst : Measurable (Prod.fst : D × D → D))
  have hψ₂ := (Complex.continuous_ofReal.measurable.comp hψ).comp
    (measurable_snd : Measurable (Prod.snd : D × D → D))
  have hG₀ : ∀ z, ‖G z‖ ≤ (A*A)*‖C z‖ := by
    intro z
    rw [Real.norm_of_nonneg (by dsimp only [G]; positivity)]
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (hψB z.1) hA) (norm_nonneg _)
  have hG : Integrable G (ν.prod ν) := (hC.norm.const_mul (A*A)).mono'
    ((((hψ.comp measurable_fst).norm.mul_const A).aestronglyMeasurable).mul hC.norm.aestronglyMeasurable)
      (ae_of_all _ hG₀)
  have hFG (z : D × D) : ‖F z‖ ≤ G z := by
    dsimp only [F,G]
    rw [norm_mul,norm_mul,Complex.norm_real,Complex.norm_real]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hψB _) (norm_nonneg _)) (norm_nonneg _)
  have hF : Integrable F (ν.prod ν) := hG.mono'
    ((hψ₁.mul hψ₂).aestronglyMeasurable.mul hC.aestronglyMeasurable) (ae_of_all _ hFG)
  have hGI : (∫ z, G z ∂ν.prod ν) ≤ (A*B)*∫ x, ‖ψ x‖ ∂ν := by
    rw [integral_prod G hG]
    have hψi : Integrable (fun x ↦ ‖ψ x‖) ν := (integrable_const A).mono'
      hψ.norm.aestronglyMeasurable (ae_of_all _ fun x ↦ by
        simpa only [Real.norm_of_nonneg (norm_nonneg (ψ x))] using hψB x)
    rw [← integral_const_mul]
    apply integral_mono_ae hG.integral_prod_left (hψi.const_mul _)
    filter_upwards [hRow] with x hx
    change (∫ y, (‖ψ x‖*A)*‖C (x,y)‖ ∂ν) ≤ _
    rw [integral_const_mul]
    exact (mul_le_mul_of_nonneg_left hx (by positivity)).trans_eq (by ring)
  have hNorm := congrArg (fun w : ℂ ↦ ‖w‖) hExact
  change ‖(variance Z P : ℂ)‖ = ‖∫ z, F z ∂ν.prod ν‖ at hNorm
  rw [Complex.norm_real,Real.norm_of_nonneg (variance_nonneg Z P)] at hNorm
  rw [hNorm]
  exact (norm_integral_le_integral_norm F).trans ((integral_mono hF.norm hG hFG).trans hGI)

end FixedMass
