import FixedMass.RareBesselSmooth

/-! The positive Bessel convolution acts on the actual L¹ and L²
representatives needed for the mixed weak source. -/

open ContinuousLinearMap Filter Function MeasureTheory PAM4D Set TopologicalSpace
open scoped BigOperators Convolution ContDiff ENNReal Topology

noncomputable section
namespace FixedMass

set_option maxHeartbeats 550000
set_option maxRecDepth 3000

theorem rareBesselKernel_even (x : Coordinates 4) : rareBesselKernel (-x) = rareBesselKernel x := by
  have h (t : ℝ) : rareBesselWeight (-x) t = rareBesselWeight x t := by
    simp only [rareBesselWeight,euclideanHeat4,squareSum,Pi.neg_apply,neg_sq]
  simp only [rareBesselKernel,rareBesselKernelENNReal,h]

theorem rareBesselConvolution_congr {f g : Coordinates 4 → ℝ}
    (h : f =ᵐ[(volume : Measure (Coordinates 4))] g) :
    rareBesselConvolution f = rareBesselConvolution g := by
  funext x
  exact integral_congr_ae (h.mono fun y hy => congrArg (rareBesselKernel (x-y) * ·) hy)

theorem rareBesselKernel_integrable_sub_right (y : Coordinates 4) :
    Integrable (fun x => rareBesselKernel (x-y)) :=
  (rareBesselKernel_integrable_sub_left y).congr (.of_forall fun x => by
    change rareBesselKernel (y-x) = rareBesselKernel (x-y)
    rw [← neg_sub x y,rareBesselKernel_even])

theorem integrable_rareBessel_mixed_kernel_of_integrable {g : Coordinates 4 → ℝ}
    (hM : Measurable g) (hg : Integrable g) :
    Integrable (fun p : Coordinates 4 × Coordinates 4 => rareBesselKernel (p.1-p.2)*g p.2)
      ((volume : Measure (Coordinates 4)).prod volume) := by
  let F (p : Coordinates 4 × Coordinates 4) := rareBesselKernel (p.1-p.2)*g p.2
  have hF : Measurable F := (measurable_rareBesselKernel.comp (measurable_fst.sub measurable_snd)).mul
    (hM.comp measurable_snd)
  refine (integrable_prod_iff' hF.aestronglyMeasurable).2
    ⟨.of_forall fun y => (rareBesselKernel_integrable_sub_right y).mul_const (g y),?_⟩
  refine hg.norm.congr (.of_forall fun y => ?_)
  change ‖g y‖ = ∫ x,‖rareBesselKernel (x-y)*g y‖
  simp_rw [norm_mul,Real.norm_of_nonneg (rareBesselKernel_nonneg _),integral_mul_const,
    integral_sub_right_eq_self rareBesselKernel y,integral_rareBesselKernel,one_mul]

theorem ae_integrable_rareBesselConvolution_row_one {g : Coordinates 4 → ℝ} (hg : Integrable g) :
    ∀ᵐ x ∂(volume : Measure (Coordinates 4)), Integrable (fun y => rareBesselKernel (x-y)*g y) := by
  let G := hg.aestronglyMeasurable.mk g
  have hG : Measurable G := hg.aestronglyMeasurable.stronglyMeasurable_mk.measurable
  have h₀ := hg.aestronglyMeasurable.ae_eq_mk
  have hR := (integrable_rareBessel_mixed_kernel_of_integrable hG (hg.congr h₀)).prod_right_ae
  exact hR.mono fun x hx => hx.congr (h₀.mono fun y hy =>
    congrArg (rareBesselKernel (x-y) * ·) hy.symm)

private theorem rareBessel_weighted_product_integrable {u w : Coordinates 4 → ℝ}
    (hu : AEStronglyMeasurable u volume) (hw : Integrable w) (hW₀ : ∀ x, 0 ≤ w x)
    (hSq : Integrable (fun y => (u y)^2*w y)) :
    Integrable (fun y => w y*u y) := by
  refine (hw.add hSq).mono' (hw.aestronglyMeasurable.mul hu) (.of_forall fun y => ?_)
  change ‖w y*u y‖ ≤ w y+(u y)^2*w y
  rw [norm_mul,Real.norm_of_nonneg (hW₀ y),Real.norm_eq_abs]
  have hy : |u y| ≤ 1+(u y)^2 := by
    have h := sq_nonneg (|u y|-1/2)
    rw [sub_sq,sq_abs] at h
    nlinarith only [h]
  calc
    w y*|u y| ≤ w y*(1+(u y)^2) := mul_le_mul_of_nonneg_left hy (hW₀ y)
    _ = _ := by ring

theorem ae_integrable_rareBesselConvolution_row_two {u : Coordinates 4 → ℝ} (hu : MemLp u 2 volume) :
    ∀ᵐ x ∂(volume : Measure (Coordinates 4)), Integrable (fun y => rareBesselKernel (x-y)*u y) := by
  have huSq := (memLp_two_iff_integrable_sq hu.aestronglyMeasurable).1 hu
  filter_upwards [ae_integrable_rareBesselConvolution_row_one huSq] with x hx
  exact rareBessel_weighted_product_integrable hu.aestronglyMeasurable (rareBesselKernel_integrable_sub_left x)
    (fun y => rareBesselKernel_nonneg (x-y)) (hx.congr (.of_forall fun y => mul_comm _ _))

theorem rareBesselConvolution_two_square_bound {u : Coordinates 4 → ℝ} (hu : MemLp u 2 volume) :
    MemLp (rareBesselConvolution u) 2 volume ∧
      (∫ x,(rareBesselConvolution u x)^2) ≤ ∫ x,(u x)^2 := by
  let U := hu.aestronglyMeasurable.mk u
  have hU : Measurable U := hu.aestronglyMeasurable.stronglyMeasurable_mk.measurable
  have hUa := hu.aestronglyMeasurable.ae_eq_mk
  have hU₂ := hu.ae_eq hUa
  rw [rareBesselConvolution_congr hUa]
  have huSq := (memLp_two_iff_integrable_sq hU₂.aestronglyMeasurable).1 hU₂
  have hMeas : Measurable (rareBesselConvolution U) :=
    ((((measurable_rareBesselKernel.comp (measurable_fst.sub measurable_snd)).mul
      (hU.comp measurable_snd)) : Measurable (fun p : Coordinates 4 × Coordinates 4 =>
        rareBesselKernel (p.1-p.2)*U p.2)).stronglyMeasurable.integral_prod_right').measurable
  have hLe : ∀ᵐ x ∂(volume : Measure (Coordinates 4)), (rareBesselConvolution U x)^2 ≤
      rareBesselConvolution (fun y => (U y)^2) x := by
    filter_upwards [ae_integrable_rareBesselConvolution_row_one huSq] with x hx
    let w (y : Coordinates 4) := rareBesselKernel (x-y)
    have h := rare_integral_weighted_sq_le U w hU.aestronglyMeasurable
      (rareBesselKernel_integrable_sub_left x) (.of_forall fun y => rareBesselKernel_nonneg (x-y))
      (hx.congr (.of_forall fun y => mul_comm _ _))
    have hMass : (∫ y,w y) = 1 :=
      (integral_sub_left_eq_self rareBesselKernel volume x).trans integral_rareBesselKernel
    rw [hMass,one_mul] at h
    change (∫ y,w y*U y)^2 ≤ ∫ y,w y*(U y)^2
    simpa only [mul_comm] using h
  have hI := rareBesselConvolution_integrable huSq
  have hSqI : Integrable (fun x => (rareBesselConvolution U x)^2) :=
    hI.mono' (hMeas.aestronglyMeasurable.pow 2)
      (hLe.mono fun x hx => (Real.norm_of_nonneg (sq_nonneg (rareBesselConvolution U x))).trans_le hx)
  refine ⟨(memLp_two_iff_integrable_sq hMeas.aestronglyMeasurable).2 hSqI,
    (integral_mono_ae hSqI hI hLe).trans_eq ?_⟩
  unfold rareBesselConvolution
  rw [integral_integral_swap (integrable_rareBessel_mixed_kernel_of_integrable (hU.pow_const 2) huSq)]
  simp_rw [integral_mul_const,integral_sub_right_eq_self rareBesselKernel,integral_rareBesselKernel,one_mul]
  exact integral_congr_ae (hUa.mono fun y hy => congrArg (· ^ (2 : ℕ)) hy.symm)

theorem rareBesselConvolution_memLp_two {u : Coordinates 4 → ℝ} (hu : MemLp u 2 volume) :
    MemLp (rareBesselConvolution u) 2 volume :=
  (rareBesselConvolution_two_square_bound hu).1

theorem rareBesselConvolution_add_row {u v : Coordinates 4 → ℝ} (x : Coordinates 4)
    (hu : Integrable (fun y => rareBesselKernel (x-y)*u y))
    (hv : Integrable (fun y => rareBesselKernel (x-y)*v y)) :
    rareBesselConvolution (fun y => u y+v y) x = rareBesselConvolution u x+rareBesselConvolution v x := by
  simp only [rareBesselConvolution,mul_add]
  exact integral_add hu hv

end FixedMass
