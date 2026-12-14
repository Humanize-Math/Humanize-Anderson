import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Integral.Bochner.Set

/-! Measurability and the twice-convolved spatial envelope for the
factored three-kernel integral. -/

open Function MeasureTheory Set

noncomputable section
namespace FixedMass

theorem measurable_integral_triple_kernel {X Ω : Type*}
    [MeasurableSpace X] [MeasurableSpace Ω] (μ : Measure X) [SFinite μ]
    (A : (X × X) × Ω → ℝ) (H : X × X → ℝ)
    (hA : Measurable A) (hH : Measurable H) :
    Measurable fun p : (X × X) × Ω ↦ ∫ q : X × X,
      A ((p.1.1,q.1),p.2)*H q*A ((q.2,p.1.2),p.2) ∂μ.prod μ := by
  have hL : Measurable (fun p : ((X × X) × Ω) × (X × X) ↦
      ((p.1.1.1,p.2.1),p.1.2)) :=
    ((measurable_fst.comp (measurable_fst.comp measurable_fst)).prodMk
      (measurable_fst.comp measurable_snd)).prodMk (measurable_snd.comp measurable_fst)
  have hR : Measurable (fun p : ((X × X) × Ω) × (X × X) ↦
      ((p.2.2,p.1.1.2),p.1.2)) :=
    ((measurable_snd.comp measurable_snd).prodMk (measurable_snd.comp (measurable_fst.comp measurable_fst))).prodMk
      (measurable_snd.comp measurable_fst)
  have hF := ((hA.comp hL).mul (hH.comp measurable_snd)).mul (hA.comp hR)
  exact (hF.stronglyMeasurable.integral_prod_right' (ν := μ.prod μ)).measurable

theorem norm_integral_triple_kernel_le {X : Type*} [MeasurableSpace X]
    (μ : Measure X) [IsProbabilityMeasure μ] (A H B : X × X → ℝ)
    {a b d : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (x y : X)
    (hA : ∀ u, ‖A (x,u)‖ ≤ a) (hH : ∀ p, ‖H p‖ ≤ b)
    (hB : ∀ v, ‖B (v,y)‖ ≤ d) :
    ‖∫ p : X × X, A (x,p.1)*H p*B (p.2,y) ∂μ.prod μ‖ ≤ a*b*d := by
  have h := norm_integral_le_of_norm_le_const (μ := μ.prod μ) (C := a*b*d)
    (f := fun p : X × X ↦ A (x,p.1)*H p*B (p.2,y)) (ae_of_all _ fun p ↦ by
      rw [norm_mul,norm_mul]
      exact mul_le_mul (mul_le_mul (hA p.1) (hH p) (norm_nonneg _) ha) (hB p.2)
        (norm_nonneg _) (mul_nonneg ha hb))
  simpa only [measureReal_univ_eq_one,mul_one] using h

set_option maxHeartbeats 850000 in
theorem abs_integral_triple_kernel_le {X : Type*} [TopologicalSpace X] [MeasurableSpace X]
    [BorelSpace X] [SecondCountableTopology X] [CompactSpace X]
    (μ : Measure X) [IsFiniteMeasure μ] (A H B W : X × X → ℝ)
    (hAC : Continuous A) (hHC : Continuous H) (hBC : Continuous B) (hWC : Continuous W)
    (hW : ∀ p, 0 ≤ W p) {a b d c : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hd : 0 ≤ d) (hc : 0 ≤ c)
    (x y : X)
    (hA : ∀ u, |A (x,u)| ≤ a*W (x,u)) (hH : ∀ p, |H p| ≤ b*W p)
    (hB : ∀ v, |B (v,y)| ≤ d*W (v,y))
    (hConv : ∀ u v, (∫ z, W (u,z)*W (z,v) ∂μ) ≤ c*W (u,v)) :
    |∫ p : X × X, A (x,p.1)*H p*B (p.2,y) ∂μ.prod μ| ≤ a*b*d*c^2*W (x,y) := by
  let F (p : X × X) := A (x,p.1)*H p*B (p.2,y)
  let G (p : X × X) := W (x,p.1)*W p*W (p.2,y)
  have hXC : Continuous (fun p : X × X ↦ (x,p.1)) := continuous_const.prodMk continuous_fst
  have hYC : Continuous (fun p : X × X ↦ (p.2,y)) := continuous_snd.prodMk continuous_const
  have hFC : Continuous F := ((hAC.comp hXC).mul hHC).mul (hBC.comp hYC)
  have hGC : Continuous G := ((hWC.comp hXC).mul hWC).mul (hWC.comp hYC)
  have hFI : Integrable F (μ.prod μ) := hFC.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hGI : Integrable G (μ.prod μ) := hGC.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hDom (p : X × X) : ‖F p‖ ≤ (a*b*d)*G p := by
    simp only [F,norm_mul,Real.norm_eq_abs]
    exact (mul_le_mul (mul_le_mul (hA p.1) (hH p) (abs_nonneg _) (mul_nonneg ha (hW _)))
      (hB p.2) (abs_nonneg _) (mul_nonneg (mul_nonneg ha (hW _)) (mul_nonneg hb (hW _)))).trans_eq (by
        dsimp only [G]; ring)
  have hSpatial : (∫ p, G p ∂μ.prod μ) ≤ c^2*W (x,y) := by
    rw [integral_prod_symm G hGI]
    have hP (z : X) : (∫ a, G (a,z) ∂μ) ≤ c*W (x,z)*W (z,y) := by
      simp only [G,integral_mul_const]
      exact mul_le_mul_of_nonneg_right (hConv x z) (hW _)
    have hXL : Continuous (fun z : X ↦ (x,z)) := continuous_const.prodMk continuous_id
    have hYL : Continuous (fun z : X ↦ (z,y)) := continuous_id.prodMk continuous_const
    have hI : Integrable (fun z : X ↦ W (x,z)*W (z,y)) μ :=
      ((hWC.comp hXL).mul (hWC.comp hYL)).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    refine (integral_mono hGI.integral_prod_right ((hI.const_mul c).congr (ae_of_all _ fun z ↦ by ring)) hP).trans ?_
    simp_rw [mul_assoc c,integral_const_mul]
    exact (mul_le_mul_of_nonneg_left (hConv x y) hc).trans_eq (by ring)
  change ‖∫ p, F p ∂μ.prod μ‖ ≤ _
  refine (norm_integral_le_integral_norm F).trans ((integral_mono hFI.norm (hGI.const_mul (a*b*d)) hDom).trans ?_)
  rw [integral_const_mul]
  exact (mul_le_mul_of_nonneg_left hSpatial (mul_nonneg (mul_nonneg ha hb) hd)).trans_eq (by ring)

end FixedMass
