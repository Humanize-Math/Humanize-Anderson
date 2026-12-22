import Critical.FinitePath
import Critical.PhysicalProbe
import Critical.PhysicalContour

/-!
# Real probes and first contact (§12, T:stay)

The endpoint entry is evaluated on the original physical inverse. An
intermediate upper law can be realized on a fresh probability space. No
nonvanishing condition is imposed on the base path. The estimate needed
at a first contact separates the scalar contour comparison, the exceptional
set and the absolute first moment of the damped entry on the good set.
-/
noncomputable section
namespace Critical.Trajectory
open PAM4D FixedMass MeasureTheory Filter Topology Paths
open scoped ENNReal FixedMass InnerProductSpace
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 850000
universe v

/-- A sufficient Fourier criterion for a real test of class C¹⁶. -/
def RealProbe (f : UnitTorusL2) : Prop :=
  (∀ᵐ z ∂(volume : Measure UnitTorus), (f z).im = 0) ∧
  Summable fun k : Grid 4 =>
    (1 + frequency k) ^ (8 : ℕ) * ‖(torusOperatorFourierBasis 1).repr f k‖

namespace FirstContact

def H (z : ℂ) := ((1 - Complex.I * z)⁻¹).re

theorem H_real (x : ℝ) : 1 - H x = quadraticDetector x := by
  simp [H,Complex.inv_re,Complex.normSq_apply,Complex.mul_re,Complex.mul_im,quadraticDetector,
    ← sq]
  field_simp

theorem H_bounds (z : ℂ) (hz : 0 ≤ z.im) :
    0 ≤ H z ∧ ‖H z‖ ≤ 1 ∧ 1 - H z ≤ ‖z‖ := by
  let c := 1 - Complex.I * z
  have hc : 1 ≤ c.re := by simp [c,Complex.mul_re,hz]
  have hn := hc.trans (Complex.re_le_norm c)
  have he : c ≠ 0 := norm_pos_iff.mp (zero_lt_one.trans_le hn)
  have hi : ‖c⁻¹‖ ≤ 1 := by rw [norm_inv]; exact inv_le_one_of_one_le₀ hn
  refine ⟨?_,?_,?_⟩
  · rw [H,Complex.inv_re]
    exact div_nonneg (zero_le_one.trans hc) (Complex.normSq_nonneg _)
  · rw [Real.norm_eq_abs]
    exact (Complex.abs_re_le_norm _).trans hi
  · change 1 - c⁻¹.re ≤ _
    rw [← Complex.one_re, ← Complex.sub_re]
    refine (Complex.re_le_norm _).trans ?_
    rw [show 1 - c⁻¹ = (c - 1)*c⁻¹ by rw [sub_mul, mul_inv_cancel₀ he, one_mul],norm_mul]
    refine (mul_le_of_le_one_right (norm_nonneg _) hi).trans_eq ?_
    simp [c,norm_mul]

variable {Y : Type*} [MeasurableSpace Y]
    (Q : ProbabilityMeasure Y) (R : Y → UnitTorusOperator) (f : UnitTorusL2)

def M (Z : Y → ℂ) := ∫ y, H (Z y) ∂(Q : Measure Y)

def realEntry (y : Y) : ℂ := ((⟪f,R y f⟫_ℂ).re : ℂ)

theorem H_integrable {Z : Y → ℂ} (hZ : AEMeasurable Z (Q : Measure Y))
    (him : ∀ᵐ y ∂(Q : Measure Y), 0 ≤ (Z y).im) :
    Integrable (fun y => H (Z y)) (Q : Measure Y) := by
  have hh : Measurable H := Complex.continuous_re.measurable.comp
    (show Continuous (fun z : ℂ => 1 - Complex.I*z) by fun_prop).measurable.inv
  exact (integrable_const (1 : ℝ)).mono' (hh.comp_aemeasurable hZ).aestronglyMeasurable
    (him.mono fun y hy => (H_bounds _ hy).2.1)

/-- The clipping exception costs at most its probability. -/
theorem damped_bound {Z : Y → ℂ} {B : Set Y}
    (hB : MeasurableSet B) (hZ : AEMeasurable Z (Q : Measure Y))
    (him : ∀ᵐ y ∂(Q : Measure Y), 0 ≤ (Z y).im)
    (hi : IntegrableOn Z Bᶜ (Q : Measure Y)) :
    1 - M Q Z ≤ (Q : Measure Y).real B + ∫ y in Bᶜ, ‖Z y‖ ∂(Q : Measure Y) := by
  have hh := H_integrable Q hZ him
  have hd : Integrable (fun y => 1 - H (Z y)) (Q : Measure Y) :=
    (integrable_const _).sub hh
  have he : 1 - M Q Z = ∫ y, 1 - H (Z y) ∂(Q : Measure Y) := by
    rw [integral_sub (integrable_const _) hh,integral_const]
    simp [M]
  rw [he, ← integral_add_compl hB hd]
  apply add_le_add
  · refine (integral_mono_ae hd.integrableOn (integrable_const (1 : ℝ)) ?_).trans_eq ?_
    · filter_upwards [ae_restrict_of_ae him] with y hy
      exact sub_le_self _ (H_bounds _ hy).1
    · rw [setIntegral_const,smul_eq_mul,mul_one]
  · refine integral_mono_ae hd.integrableOn hi.norm ?_
    filter_upwards [ae_restrict_of_ae him] with y hy
    exact (H_bounds _ hy).2.2

/-- Scalar lift at the first contact, before any use of the detector.
The random variable Z represents the entry at positive imaginary height. -/
def SmallLift (δ : ℝ) : Prop :=
  ∃ (Z : Y → ℂ) (B : Set Y), MeasurableSet B ∧ AEMeasurable Z (Q : Measure Y) ∧
    (∀ᵐ y ∂(Q : Measure Y), 0 ≤ (Z y).im) ∧ IntegrableOn Z Bᶜ (Q : Measure Y) ∧
    |M Q (realEntry R f) - M Q Z| + (Q : Measure Y).real B +
      (∫ y in Bᶜ, ‖Z y‖ ∂(Q : Measure Y)) < δ

variable {Q R f}

theorem SmallLift.small {δ : ℝ} (h : SmallLift Q R f δ) :
    1 - M Q (realEntry R f) < δ := by
  obtain ⟨Z,B,hB,hZ,him,hi,hs⟩ := h
  linarith only [hs,damped_bound Q hB hZ him hi,neg_le_abs (M Q (realEntry R f) - M Q Z)]


/-- Exact push-forward identity for the paper's bounded probe. No first
moment is required for the unregularized physical inverse. -/
theorem probeTest_eq {μ : Law} {w : Grid 4 → ℂ} (hw : FourierForm.Bounded w)
    (hf : ∀ A : UnitTorusOperator, MatrixProbe.diag (kernel16 A) w = (⟪f,A f⟫_ℂ).re)
    (hR : AEMeasurable (fun y => kernel16 (R y)) (Q : Measure Y))
    (hμ : (Q : Measure Y).map (fun y => kernel16 (R y)) = (μ : Measure Fourier)) :
    probeTest μ MatrixProbe.diag w = 1 - M Q (realEntry R f) := by
  obtain ⟨L,hL⟩ := MatrixProbe.diag_linear hw
  have hm : Measurable (fun x => MatrixProbe.diag x w) := by
    simp_rw [hL]
    exact L.continuous.measurable
  have he : AEMeasurable (realEntry R f) (Q : Measure Y) := by
    unfold realEntry
    simp_rw [← hf]
    exact Complex.continuous_ofReal.measurable.comp_aemeasurable (hm.comp_aemeasurable hR)
  have hi := H_integrable Q he (ae_of_all _ fun y => by simp [realEntry])
  have hd : 1 - M Q (realEntry R f) =
      ∫ y, 1 - H (realEntry R f y) ∂(Q : Measure Y) := by
    rw [integral_sub (integrable_const _) hi,integral_const]
    simp [M]
  have hg : Measurable (fun x => quadraticDetector (MatrixProbe.diag x w)) :=
    quadraticDetector_measurable.comp hm
  rw [probeTest,← hμ,integral_map hR hg.aestronglyMeasurable,hd]
  exact integral_congr_ae (ae_of_all _ fun y => by simp only [hf,realEntry,H_real])

/-- A modewise split at |e| = G. Write S = s² for a dimensionless
operator s²H, or S = 1 for the original operator. -/
private theorem mode_bound {S η G e d : ℝ} {a x p : ℂ}
    (hS : 0 < S) (hη : 0 < η) (hG : 0 < G)
    (hres : |e| ≤ G → ‖p‖ ≤ d/G)
    (hX : ((e : ℂ) - ((S*η : ℝ) : ℂ)*Complex.I)*x = (S : ℂ)*a) :
    ‖a‖ * ‖x‖ ≤ (2*‖a-p‖^2 + 2*d^2/G^2)/η + S/G*‖a‖^2 := by
  let c := (e : ℂ) - ((S*η : ℝ) : ℂ)*Complex.I
  have hn : ‖c‖*‖x‖ = S*‖a‖ := by
    rw [← norm_mul,hX,norm_mul,Complex.norm_real,Real.norm_of_nonneg hS.le]
  by_cases he : |e| ≤ G
  · have hl : S*η ≤ ‖c‖ := by
      simpa [c,abs_of_pos (mul_pos hS hη)] using Complex.abs_im_le_norm c
    have hu : ‖x‖ ≤ ‖a‖/η := by
      rw [le_div_iff₀ hη,mul_comm]
      apply le_of_mul_le_mul_left _ hS
      rw [← mul_assoc]
      exact (mul_le_mul_of_nonneg_right hl (norm_nonneg _)).trans_eq hn
    have ha : ‖a‖ ≤ ‖a-p‖ + d/G := by
      exact (sub_le_iff_le_add.mp (norm_sub_norm_le a p)).trans (add_le_add le_rfl (hres he))
    refine (mul_le_mul_of_nonneg_left hu (norm_nonneg _)).trans
      ((le_add_of_le_of_nonneg ?_ (by positivity)))
    rw [← mul_div_assoc,← sq]
    apply div_le_div_of_nonneg_right _ hη.le
    refine (pow_le_pow_left₀ (norm_nonneg _) ha 2).trans ?_
    rw [mul_div_assoc,← div_pow]
    nlinarith only [sq_nonneg (‖a-p‖ - d/G)]
  · have hh : |e| ≤ ‖c‖ := by simpa [c] using Complex.abs_re_le_norm c
    have hu : ‖x‖ ≤ S/G*‖a‖ := by
      rw [div_mul_eq_mul_div, le_div_iff₀ hG,mul_comm]
      exact (mul_le_mul_of_nonneg_right ((le_of_not_ge he).trans hh) (norm_nonneg _)).trans_eq hn
    refine (mul_le_mul_of_nonneg_left hu (norm_nonneg _)).trans
      (le_add_of_nonneg_of_le (by positivity) ?_)
    exact le_of_eq (by ring)

private theorem parseval (v : HilbertBasis ℕ ℂ UnitTorusL2) (y : UnitTorusL2) :
    HasSum (fun j => ‖⟪v j,y⟫_ℂ‖^2) (‖y‖^2) := by
  refine (v.orthonormal.inner_products_summable y).hasSum_iff.mpr ?_
  have hp := lp.norm_rpow_eq_tsum (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal) (v.repr y)
  simpa [Real.rpow_two,HilbertBasis.repr_apply_apply] using hp.symm

private theorem weighted_squares {ι : Type} [Fintype ι] (a : ι → ℂ) (b : ι → ℝ) :
    (∑ k, ‖a k‖*b k)^2 ≤ (∑ k, ‖a k‖) * ∑ k, ‖a k‖*(b k)^2 := by
  refine Finset.sum_sq_le_sum_mul_sum_of_sq_eq_mul _ (fun k _ => norm_nonneg _)
    (fun k _ => by positivity) (fun k _ => by ring)

/-- T:stay with a separate approximate eigenvalue ωₖ for each input
Fourier wave and a common spectral gap G. Weighted Cauchy–Schwarz
gives a linear combination of individual squared residuals. -/
theorem waves_bound {ι : Type} [Fintype ι] (a : ι → ℂ)
    {S η G : ℝ} {ω : ι → ℝ} {f X : UnitTorusL2} {p r : ι → UnitTorusL2}
    (v : HilbertBasis ℕ ℂ UnitTorusL2) (e : ℕ → ℝ)
    (hS : 0 < S) (hη : 0 < η) (hG : 0 < G) (hg : ∀ k, 2*G ≤ |ω k|)
    (hres : ∀ k j, ((e j : ℂ) - (ω k : ℂ))*⟪v j,p k⟫_ℂ = ⟪v j,r k⟫_ℂ)
    (hX : ∀ j, ((e j : ℂ) - ((S*η : ℝ) : ℂ)*Complex.I)*⟪v j,X⟫_ℂ =
      (S : ℂ)*⟪v j,f⟫_ℂ) :
    ‖⟪f,X⟫_ℂ‖ ≤ (2*‖f - ∑ k, a k • p k‖^2 +
      2*((∑ k, ‖a k‖) * ∑ k, ‖a k‖*‖r k‖^2)/G^2)/η + S/G*‖f‖^2 := by
  let P := ∑ k, a k • p k
  have hr : HasSum (fun j => ∑ k, ‖a k‖*‖⟪v j,r k⟫_ℂ‖^2) (∑ k, ‖a k‖*‖r k‖^2) :=
    hasSum_sum fun k _ => (parseval v (r k)).mul_left _
  have hd := hr.mul_left (∑ k, ‖a k‖)
  have hh := ((((parseval v (f-P)).mul_left 2).add ((hd.mul_left 2).div_const (G^2))).div_const η).add
    ((parseval v f).mul_left (S/G))
  apply (v.hasSum_inner_mul_inner f X).norm_le_of_bounded hh
  intro j
  have hp (he : |e j| ≤ G) :
      ‖⟪v j,P⟫_ℂ‖ ≤ (∑ k, ‖a k‖*‖⟪v j,r k⟫_ℂ‖)/G := by
    rw [show P = _ from rfl,inner_sum,Finset.sum_div]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun k _ => ?_)
    have hb : G ≤ |e j - ω k| := by
      rw [abs_sub_comm]
      linarith only [hg k,he,abs_sub_abs_le_abs_sub (ω k) (e j)]
    rw [inner_smul_right,norm_mul,mul_div_assoc]
    apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
    rw [le_div_iff₀ hG,mul_comm,← hres,norm_mul,← Complex.ofReal_sub,
      Complex.norm_real,Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_right hb (norm_nonneg _)
  simp only [norm_mul,norm_inner_symm f (v j),inner_sub_right]
  refine (mode_bound hS hη hG hp (hX j)).trans ?_
  gcongr
  exact weighted_squares a (fun k => ‖⟪v j,r k⟫_ℂ‖)

/-- Spectral theorem estimate in T:stay. The residual is small in L²
after division by G. No eigenvalue ordering or counting enters this step. -/
theorem residual_bound {S η G ω : ℝ} {f X p r : UnitTorusL2}
    (v : HilbertBasis ℕ ℂ UnitTorusL2) (e : ℕ → ℝ)
    (hS : 0 < S) (hη : 0 < η) (hG : 0 < G) (hg : 2*G ≤ |ω|)
    (hres : ∀ j, ((e j : ℂ) - (ω : ℂ))*⟪v j,p⟫_ℂ = ⟪v j,r⟫_ℂ)
    (hX : ∀ j, ((e j : ℂ) - ((S*η : ℝ) : ℂ)*Complex.I)*⟪v j,X⟫_ℂ =
      (S : ℂ)*⟪v j,f⟫_ℂ) :
    ‖⟪f,X⟫_ℂ‖ ≤ (2*‖f-p‖^2 + 2*‖r‖^2/G^2)/η + S/G*‖f‖^2 := by
  simpa using waves_bound (fun _ : Unit => (1 : ℂ)) (ω := fun _ => ω)
    (p := fun _ => p) (r := fun _ => r) v e hS hη hG (fun _ => hg) (fun _ => hres) hX



/-- Energy identities suffice for a single corrector. In particular
this route avoids selecting any spectral basis for the original operator. -/
def Energy (S η G : ℝ) (f : UnitTorusL2) (z : ℂ) (E D : ℝ) : Prop :=
  ∃ (ω : ℝ) (X p r : UnitTorusL2), 2*G ≤ |ω| ∧ z = ⟪f,X⟫_ℂ ∧ z.im = η*‖X‖^2 ∧
    ‖f-p‖^2 ≤ E ∧ ‖r‖^2 ≤ D ∧
    ((ω : ℂ) + ((S*η : ℝ) : ℂ)*Complex.I)*⟪X,p⟫_ℂ =
      (S : ℂ)*⟪f,p⟫_ℂ - ⟪X,r⟫_ℂ

private theorem energy_estimate {S η G F e w x q : ℝ}
    (hS : 0 < S) (hη : 0 < η) (hG : 0 < G)
    (hx : η*x^2 ≤ q) (hq : q ≤ F*x)
    (hu : q ≤ S*(F*(F+e))/(2*G) + x*(e + w/2)) :
    q ≤ (2*e^2 + 2*w^2)/η + S/G*F^2 := by
  by_cases hg : G ≤ S*η
  · have hb : q ≤ F^2/η := by
      rw [le_div_iff₀ hη]
      nlinarith only [sq_nonneg (η*x-F),mul_le_mul_of_nonneg_left hx hη.le,
        mul_le_mul_of_nonneg_left hq hη.le]
    refine le_add_of_nonneg_of_le (by positivity) (hb.trans ?_)
    rw [div_mul_eq_mul_div,div_le_div_iff₀ hη hG]
    nlinarith only [mul_le_mul_of_nonneg_left hg (sq_nonneg F)]
  have he : S*(F*(F+e))/(2*G) ≤ 3/4*(S/G*F^2) + e^2/(4*η) := by
    refine le_trans (b := 3/4*(S/G*F^2) + S*e^2/(4*G)) ?_ (add_le_add le_rfl ?_)
    · rw [show 3/4*(S/G*F^2) + S*e^2/(4*G) =
          (3*S*F^2 + S*e^2)/(4*G) by ring,
        show S*(F*(F+e))/(2*G) = (2*S*(F*(F+e)))/(4*G) by ring]
      apply div_le_div_of_nonneg_right _ (by positivity)
      linarith only [mul_nonneg hS.le (sq_nonneg (F-e))]
    · rw [div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith only [mul_le_mul_of_nonneg_right (le_of_not_ge hg) (sq_nonneg e)]
  have hl : x*(e+w/2) ≤ q/4 + (e+w/2)^2/η := by
    rw [← sub_le_iff_le_add', le_div_iff₀ hη]
    linarith only [mul_le_mul_of_nonneg_left hx hη.le,sq_nonneg (η*x - 2*(e+w/2))]
  have hh : e^2/(4*η) + (e+w/2)^2/η ≤ 3/4*((2*e^2+2*w^2)/η) := by
    rw [show e^2/(4*η) + (e+w/2)^2/η = (e^2/4 + (e+w/2)^2)/η by ring,
      ← mul_div_assoc]
    apply div_le_div_of_nonneg_right _ hη.le
    linarith only [sq_nonneg (e-2*w),sq_nonneg w]
  linarith only [hu,he,hl,hh]

theorem Energy.bound {S η G E D : ℝ} {z : ℂ}
    (h : Energy S η G f z E D) (hS : 0 < S) (hη : 0 < η) (hG : 0 < G) :
    ‖z‖ ≤ (2*E + 2*D/G^2)/η + S/G*‖f‖^2 := by
  obtain ⟨ω,X,p,r,hg,rfl,hi,hE,hD,hpair⟩ := h
  have hc : 2*G ≤ ‖(ω : ℂ) + ((S*η : ℝ) : ℂ)*Complex.I‖ := by
    refine hg.trans ?_
    simpa using Complex.abs_re_le_norm ((ω : ℂ) + ((S*η : ℝ) : ℂ)*Complex.I)
  have hp : ‖p‖ ≤ ‖f‖ + ‖f-p‖ := by
    simpa only [add_comm, norm_sub_rev p f] using sub_le_iff_le_add.mp (norm_sub_norm_le p f)
  have hb : ‖⟪X,p⟫_ℂ‖ ≤ (S*(‖f‖*(‖f‖+‖f-p‖)) + ‖X‖*‖r‖)/(2*G) := by
    rw [le_div_iff₀ (by positivity),mul_comm]
    refine (mul_le_mul_of_nonneg_right hc (norm_nonneg _)).trans ?_
    rw [← norm_mul,hpair]
    refine (norm_sub_le _ _).trans (add_le_add ?_ (norm_inner_le_norm _ _))
    rw [norm_mul,Complex.norm_real,Real.norm_of_nonneg hS.le]
    exact mul_le_mul_of_nonneg_left
      ((norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left hp (norm_nonneg _))) hS.le
  have hu : ‖⟪f,X⟫_ℂ‖ ≤ S*(‖f‖*(‖f‖+‖f-p‖))/(2*G) + ‖X‖*(‖f-p‖ + ‖r‖/G/2) := by
    rw [norm_inner_symm]
    have he := sub_le_iff_le_add.mp (norm_sub_norm_le ⟪X,f⟫_ℂ ⟪X,p⟫_ℂ)
    rw [← inner_sub_right] at he
    refine (he.trans (add_le_add (norm_inner_le_norm _ _) hb)).trans_eq ?_
    ring
  have hi' : η*‖X‖^2 ≤ ‖⟪f,X⟫_ℂ‖ :=
    hi.ge.trans ((le_abs_self _).trans (Complex.abs_im_le_norm _))
  refine (energy_estimate hS hη hG hi' (norm_inner_le_norm _ _) hu).trans ?_
  rw [div_pow,mul_div_assoc (2 : ℝ) D (G^2)]
  gcongr

/-- On each sample a basis and finitely many correctors may be selected
separately. For the physical operator use one term. For a general f at
the first contact use its Fourier polynomial. The tail is included in E.
Only the two squared errors E and D have to be integrated. -/
def ResidualData (S η G : ℝ) (f : UnitTorusL2) (z : ℂ) (E D : ℝ) : Prop :=
  Energy S η G f z E D ∨
  ∃ (v : HilbertBasis ℕ ℂ UnitTorusL2) (e : ℕ → ℝ) (X : UnitTorusL2)
    (ι : Type) (_ : Fintype ι) (a : ι → ℂ) (ω : ι → ℝ) (p r : ι → UnitTorusL2),
    z = ⟪f,X⟫_ℂ ∧ (∀ k, 2*G ≤ |ω k|) ∧ ‖f - ∑ k, a k • p k‖^2 ≤ E ∧
    (∑ k, ‖a k‖) * (∑ k, ‖a k‖*‖r k‖^2) ≤ D ∧
    (∀ k j, ((e j : ℂ) - (ω k : ℂ))*⟪v j,p k⟫_ℂ = ⟪v j,r k⟫_ℂ) ∧
    ∀ j, ((e j : ℂ) - ((S*η : ℝ) : ℂ)*Complex.I)*⟪v j,X⟫_ℂ = (S : ℂ)*⟪v j,f⟫_ℂ

theorem ResidualData.single {S η G ω E D : ℝ} {f X p r : UnitTorusL2}
    (v : HilbertBasis ℕ ℂ UnitTorusL2) (e : ℕ → ℝ)
    (hg : 2*G ≤ |ω|) (hE : ‖f-p‖^2 ≤ E) (hD : ‖r‖^2 ≤ D)
    (hres : ∀ j, ((e j : ℂ) - (ω : ℂ))*⟪v j,p⟫_ℂ = ⟪v j,r⟫_ℂ)
    (hX : ∀ j, ((e j : ℂ) - ((S*η : ℝ) : ℂ)*Complex.I)*⟪v j,X⟫_ℂ =
      (S : ℂ)*⟪v j,f⟫_ℂ) :
    ResidualData S η G f ⟪f,X⟫_ℂ E D := by
  right
  refine ⟨v,e,X,Unit,inferInstance,fun _ => 1,fun _ => ω,fun _ => p,fun _ => r,
    rfl,fun _ => hg,?_,?_,fun _ => hres,hX⟩
  · simpa using hE
  · simpa using hD


def coeff (f : UnitTorusL2) (k : Grid 4) := (torusOperatorFourierBasis 1).repr f k

def weight (f : UnitTorusL2) := ∑' k : Grid 4, (1 + frequency k) ^ (8 : ℕ) * ‖coeff f k‖

theorem coeff_sum (hf : RealProbe f) (J : Finset (Grid 4)) :
    (∑ k : J, ‖coeff f k‖) ≤ weight f := by
  rw [Finset.sum_coe_sort J (fun k => ‖coeff f k‖)]
  have hp (k : Grid 4) : 0 ≤ frequency k := Finset.sum_nonneg fun _ _ => sq_nonneg _
  refine (Finset.sum_le_sum fun k _ => ?_).trans (hf.2.sum_le_tsum J (fun k _ => by positivity))
  exact le_mul_of_one_le_left (norm_nonneg _) (one_le_pow₀ (by linarith [hp k]))

/-- An order-16 weighted Fourier sum bounds the discarded tail. In
particular, taking T = n² gives the n⁻¹⁶ estimate used in T:stay. -/
theorem fourier_tail (hf : RealProbe f) (J : Finset (Grid 4)) {T : ℝ} (hT : 0 < T)
    (hJ : ∀ k ∉ J, T ≤ 1 + frequency k) :
    ‖f - ∑ k : J, coeff f k • torusOperatorMode 1 k‖ ≤ weight f/T^8 := by
  rw [Finset.sum_coe_sort J (fun k => coeff f k • torusOperatorMode 1 k)]
  let b (k : Grid 4) := coeff f k • torusOperatorMode 1 k
  let c (k : Grid 4) := if k ∈ J then b k else 0
  have hc : HasSum c (∑ k ∈ J, b k) := by
    have hh : HasSum c (∑ k ∈ J, c k) :=
      hasSum_sum_of_ne_finset_zero fun k hk => if_neg hk
    simpa only [Finset.sum_congr (s₁ := J) (s₂ := J) (f := c) (g := b) rfl
      (fun k hk => if_pos hk)] using hh
  have hb : HasSum b f := by
    simpa only [b,coeff,torusOperatorFourierBasis_apply]
      using (torusOperatorFourierBasis 1).hasSum_repr f
  apply (hb.sub hc).norm_le_of_bounded (hf.2.hasSum.div_const (T^8))
  intro k
  change ‖b k - c k‖ ≤ (1 + frequency k)^8 * ‖coeff f k‖ / T^8
  by_cases hk : k ∈ J
  · rw [show c k = b k from if_pos hk,sub_self,norm_zero]
    positivity
  · rw [show c k = 0 from if_neg hk,sub_zero]
    unfold b
    rw [norm_smul,(torusOperatorMode_orthonormal 1).norm_eq_one,mul_one,
      le_div_iff₀ (by positivity),mul_comm]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hT.le (hJ _ hk) 8) (norm_nonneg _)

/-- Individual wave estimates give a single pair of error bounds for f.
The frequency-dependent shifts ωₖ need only obey a common lower bound. -/
theorem ResidualData.fourier (hf : RealProbe f) (J : Finset (Grid 4))
    {S η G T E D : ℝ} {ω : J → ℝ} {X : UnitTorusL2} {p r : J → UnitTorusL2}
    (v : HilbertBasis ℕ ℂ UnitTorusL2) (e : ℕ → ℝ)
    (hT : 0 < T) (hJ : ∀ k ∉ J, T ≤ 1 + frequency k)
    (hg : ∀ k, 2*G ≤ |ω k|)
    (hE : 2*(weight f/T^8)^2 +
      2*(weight f * ∑ k : J, ‖coeff f k‖*‖torusOperatorMode 1 k - p k‖^2) ≤ E)
    (hD : weight f * (∑ k : J, ‖coeff f k‖*‖r k‖^2) ≤ D)
    (hres : ∀ k j, ((e j : ℂ) - (ω k : ℂ))*⟪v j,p k⟫_ℂ = ⟪v j,r k⟫_ℂ)
    (hX : ∀ j, ((e j : ℂ) - ((S*η : ℝ) : ℂ)*Complex.I)*⟪v j,X⟫_ℂ =
      (S : ℂ)*⟪v j,f⟫_ℂ) :
    ResidualData S η G f ⟪f,X⟫_ℂ E D := by
  let a (k : J) := coeff f k
  let u (k : J) := torusOperatorMode 1 k - p k
  right
  refine ⟨v,e,X,J,inferInstance,a,ω,p,r,rfl,hg,?_,?_,hres,hX⟩
  · have hs : ‖∑ k, a k • u k‖^2 ≤ weight f * ∑ k, ‖a k‖*‖u k‖^2 := by
      refine (pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le _ _) 2).trans ?_
      simp_rw [norm_smul]
      exact (weighted_squares a (fun k => ‖u k‖)).trans
        (mul_le_mul_of_nonneg_right (coeff_sum hf J) (by positivity))
    have ht := fourier_tail hf J hT hJ
    have he : f - ∑ k, a k • p k =
        (f - ∑ k, a k • torusOperatorMode 1 k) + ∑ k, a k • u k := by
      simp only [u,smul_sub,Finset.sum_sub_distrib]
      abel
    rw [he]
    refine le_trans ?_ hE
    refine (pow_le_pow_left₀ (norm_nonneg _) (norm_add_le _ _) 2).trans ?_
    have hb (x y : ℝ) : (x+y)^2 ≤ 2*x^2 + 2*y^2 := by nlinarith only [sq_nonneg (x-y)]
    exact (hb _ _).trans (add_le_add
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) ht 2) (by norm_num))
      (mul_le_mul_of_nonneg_left hs (by norm_num)))
  · exact (mul_le_mul_of_nonneg_right (coeff_sum hf J) (by positivity)).trans hD

theorem ResidualData.bound {S η G E D : ℝ} {z : ℂ}
    (h : ResidualData S η G f z E D) (hS : 0 < S) (hη : 0 < η) (hG : 0 < G) :
    ‖z‖ ≤ (2*E + 2*D/G^2)/η + S/G*‖f‖^2 := by
  rcases h with h | h
  · exact h.bound hS hη hG
  obtain ⟨v,e,X,ι,m,a,ω,p,r,rfl,hg,hE,hD,hres,hX⟩ := h
  refine (waves_bound a v e hS hη hG hg hres hX).trans ?_
  gcongr

/-- Root-mean-square estimates for the corrector error and its residual
suffice for the first-moment input to the scalar contradiction. -/
theorem SmallLift.of_residual {B : Set Y} {Z : Y → ℂ} {E D : Y → ℝ} {δ S η G : ℝ}
    (hS : 0 < S) (hη : 0 < η) (hG : 0 < G)
    (hB : MeasurableSet B) (hZ : AEMeasurable Z (Q : Measure Y))
    (him : ∀ᵐ y ∂(Q : Measure Y), 0 ≤ (Z y).im)
    (hE : IntegrableOn E Bᶜ (Q : Measure Y)) (hD : IntegrableOn D Bᶜ (Q : Measure Y))
    (hr : ∀ᵐ y ∂(Q : Measure Y).restrict Bᶜ, ResidualData S η G f (Z y) (E y) (D y))
    (hc : |M Q (realEntry R f) - M Q Z| + (Q : Measure Y).real B +
      ((2*(∫ y in Bᶜ, E y ∂(Q : Measure Y)) +
       2*(∫ y in Bᶜ, D y ∂(Q : Measure Y))/G^2)/η + S/G*‖f‖^2) < δ) :
    SmallLift Q R f δ := by
  let L (y : Y) := (2*E y + 2*D y/G^2)/η + S/G*‖f‖^2
  have hh : ∀ᵐ y ∂(Q : Measure Y).restrict Bᶜ, ‖Z y‖ ≤ L y :=
    hr.mono fun _ hy => hy.bound hS hη hG
  unfold IntegrableOn at hE hD
  have hu : Integrable (fun y => 2*E y + 2*D y/G^2) ((Q : Measure Y).restrict Bᶜ) :=
    (hE.const_mul 2).add ((hD.const_mul 2).div_const (G^2))
  have hi : Integrable L ((Q : Measure Y).restrict Bᶜ) :=
    (hu.div_const η).add (integrable_const _)
  have hz : IntegrableOn Z Bᶜ (Q : Measure Y) :=
    hi.mono' hZ.restrict.aestronglyMeasurable hh
  refine ⟨Z,B,hB,hZ,him,hz,lt_of_le_of_lt (add_le_add le_rfl ?_) hc⟩
  refine (integral_mono_ae hz.norm hi hh).trans ?_
  unfold L
  rw [integral_add (hu.div_const η) (integrable_const _),
    integral_div,integral_add (hE.const_mul 2) ((hD.const_mul 2).div_const _),
    integral_const_mul,integral_div,integral_const_mul,setIntegral_const,smul_eq_mul]
  exact add_le_add le_rfl (mul_le_of_le_one_left (by positivity) measureReal_le_one)


/-- The diagonal resolvent equations also explain the half-plane
condition on the lifted scalar. -/
theorem resolvent_im {S η : ℝ} {f X : UnitTorusL2}
    (v : HilbertBasis ℕ ℂ UnitTorusL2) (e : ℕ → ℝ) (hS : 0 < S)
    (hX : ∀ j, ((e j : ℂ) - ((S*η : ℝ) : ℂ)*Complex.I)*⟪v j,X⟫_ℂ =
      (S : ℂ)*⟪v j,f⟫_ℂ) :
    (⟪f,X⟫_ℂ).im = η*‖X‖^2 := by
  refine ((v.hasSum_inner_mul_inner f X).mapL Complex.imCLM).unique ?_
  refine ((parseval v X).mul_left η).congr_fun fun j => ?_
  change (⟪f,v j⟫_ℂ*⟪v j,X⟫_ℂ).im = η*‖⟪v j,X⟫_ℂ‖^2
  rw [← inner_conj_symm, Complex.sq_norm, Complex.normSq_apply,
    Complex.mul_im, Complex.conj_re,Complex.conj_im]
  have hr := congrArg Complex.re (hX j)
  have hi := congrArg Complex.im (hX j)
  simp only [Complex.mul_re,Complex.mul_im,Complex.sub_re,Complex.sub_im,
    Complex.ofReal_re,Complex.ofReal_im,Complex.I_re,Complex.I_im,
    zero_mul,mul_zero,mul_one,add_zero,sub_zero,zero_sub] at hr hi
  apply mul_left_cancel₀ hS.ne'
  linarith only [congrArg (fun t => t * (⟪v j,X⟫_ℂ).im) hr,
    congrArg (fun t => t * (⟪v j,X⟫_ℂ).re) hi]

theorem ResidualData.im_nonneg {S η G E D : ℝ} {z : ℂ}
    (h : ResidualData S η G f z E D) (hS : 0 < S) (hη : 0 < η) : 0 ≤ z.im := by
  rcases h with h | h
  · obtain ⟨ω,X,p,r,_,_,hi,_⟩ := h
    rw [hi]
    positivity
  obtain ⟨v,e,X,ι,m,a,ω,p,r,rfl,_,_,_,_,hX⟩ := h
  rw [resolvent_im v e hS hX]
  positivity

/-- First-contact inputs at one mass. On B the damped observable can be
set to zero before the contour comparison. On the good set its value is
prescribed by the diagonal resolvent equations. Only the comparison,
clipping probability and two squared errors enter the budget. -/
def ResidualExit (Q : ProbabilityMeasure Y) (R : Y → UnitTorusOperator) (f : UnitTorusL2)
    (δ : ℝ) : Prop :=
  ∃ (S η G : ℝ) (Z : Y → ℂ) (B : Set Y) (E D : Y → ℝ),
    0 < S ∧ 0 < η ∧ 0 < G ∧ MeasurableSet B ∧ AEMeasurable Z (Q : Measure Y) ∧
    IntegrableOn E Bᶜ (Q : Measure Y) ∧ IntegrableOn D Bᶜ (Q : Measure Y) ∧
    (∀ᵐ y ∂(Q : Measure Y), (y ∈ B → Z y = 0) ∧
      (y ∉ B → ResidualData S η G f (Z y) (E y) (D y))) ∧
    |M Q (realEntry R f) - M Q Z| + (Q : Measure Y).real B +
      ((2*(∫ y in Bᶜ, E y ∂(Q : Measure Y)) +
       2*(∫ y in Bᶜ, D y ∂(Q : Measure Y))/G^2)/η + S/G*‖f‖^2) < δ


/-- Uniform second moments for each wave suffice. This summation
does not require any independence between different frequencies. -/
theorem wave_average (Q : ProbabilityMeasure Y) (B : Set Y) (hf : RealProbe f)
    (J : Finset (Grid 4)) (F : J → Y → ℝ) {C : ℝ} (hC : 0 ≤ C)
    (hi : ∀ k, IntegrableOn (F k) Bᶜ (Q : Measure Y) ∧
      (∫ y in Bᶜ, F k y ∂(Q : Measure Y)) ≤ C) :
    IntegrableOn (fun y => weight f * ∑ k : J, ‖coeff f k‖ * F k y) Bᶜ (Q : Measure Y) ∧
    (∫ y in Bᶜ, weight f * ∑ k : J, ‖coeff f k‖ * F k y ∂(Q : Measure Y)) ≤ weight f^2*C := by
  have hw : 0 ≤ weight f := le_trans (Finset.sum_nonneg fun _ _ => norm_nonneg _)
    (coeff_sum hf J)
  have ih (k : J) (_ : k ∈ Finset.univ) :
      Integrable (fun y => ‖coeff f k‖ * F k y) ((Q : Measure Y).restrict Bᶜ) :=
    (hi k).1.const_mul _
  refine ⟨(integrable_finset_sum _ ih).const_mul _,?_⟩
  rw [integral_const_mul,integral_finset_sum _ ih,sq,mul_assoc]
  apply mul_le_mul_of_nonneg_left _ hw
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (coeff_sum hf J) hC)
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun k _ => ?_
  rw [integral_const_mul]
  exact mul_le_mul_of_nonneg_left (hi k).2 (norm_nonneg _)

/-- First-contact input from the individual two-corrector estimates.
The frame may vary with the sample. No measurability of its eigenvectors
is needed for this implication. -/
theorem ResidualExit.of_waves (hf : RealProbe f) (J : Finset (Grid 4))
    {S η G T C₁ C₂ δ : ℝ} {Z : Y → ℂ} {B : Set Y} (p r : Y → J → UnitTorusL2)
    (hS : 0 < S) (hη : 0 < η) (hG : 0 < G)
    (hT : 0 < T) (hJ : ∀ k ∉ J, T ≤ 1 + frequency k) (hC₁ : 0 ≤ C₁) (hC₂ : 0 ≤ C₂)
    (hB : MeasurableSet B) (hZ : AEMeasurable Z (Q : Measure Y))
    (hE : ∀ k : J, IntegrableOn (fun y => ‖torusOperatorMode 1 k - p y k‖^2) Bᶜ (Q : Measure Y) ∧
      (∫ y in Bᶜ, ‖torusOperatorMode 1 k - p y k‖^2 ∂(Q : Measure Y)) ≤ C₁)
    (hD : ∀ k : J, IntegrableOn (fun y => ‖r y k‖^2) Bᶜ (Q : Measure Y) ∧
      (∫ y in Bᶜ, ‖r y k‖^2 ∂(Q : Measure Y)) ≤ C₂)
    (hr : ∀ᵐ y ∂(Q : Measure Y), (y ∈ B → Z y = 0) ∧
      (y ∉ B → ∃ (v : HilbertBasis ℕ ℂ UnitTorusL2) (e : ℕ → ℝ) (X : UnitTorusL2) (ω : J → ℝ),
        Z y = ⟪f,X⟫_ℂ ∧ (∀ k, 2*G ≤ |ω k|) ∧
        (∀ k j, ((e j : ℂ) - (ω k : ℂ))*⟪v j,p y k⟫_ℂ = ⟪v j,r y k⟫_ℂ) ∧
        ∀ j, ((e j : ℂ) - ((S*η : ℝ) : ℂ)*Complex.I)*⟪v j,X⟫_ℂ = (S : ℂ)*⟪v j,f⟫_ℂ))
    (hc : |M Q (realEntry R f) - M Q Z| + (Q : Measure Y).real B +
      ((2*(2*(weight f/T^8)^2 + 2*(weight f^2*C₁)) +
       2*(weight f^2*C₂)/G^2)/η + S/G*‖f‖^2) < δ) :
    ResidualExit Q R f δ := by
  let A (y : Y) := weight f * ∑ k : J, ‖coeff f k‖*‖torusOperatorMode 1 k - p y k‖^2
  let E (y : Y) := 2*(weight f/T^8)^2 + 2*A y
  let D (y : Y) := weight f * ∑ k : J, ‖coeff f k‖*‖r y k‖^2
  obtain ⟨iA,bA⟩ := wave_average Q B hf J
    (fun k y => ‖torusOperatorMode 1 k - p y k‖^2) hC₁ hE
  obtain ⟨iD,bD⟩ := wave_average Q B hf J (fun k y => ‖r y k‖^2) hC₂ hD
  change Integrable A ((Q : Measure Y).restrict Bᶜ) at iA
  have bE : (∫ y in Bᶜ, E y ∂(Q : Measure Y)) ≤ 2*(weight f/T^8)^2 + 2*(weight f^2*C₁) := by
    unfold E
    rw [integral_add (integrable_const _) (iA.const_mul _),setIntegral_const,
      smul_eq_mul,integral_const_mul]
    exact add_le_add (mul_le_of_le_one_left (by positivity) measureReal_le_one)
      (mul_le_mul_of_nonneg_left bA (by norm_num : (0 : ℝ) ≤ 2))
  refine ⟨S,η,G,Z,B,E,D,hS,hη,hG,hB,hZ,(integrable_const _).add (iA.const_mul _),iD,?_,?_⟩
  · filter_upwards [hr] with y hy
    refine ⟨hy.1,fun h => ?_⟩
    obtain ⟨v,e,X,ω,hz,hg,hres,hX⟩ := hy.2 h
    rw [hz]
    exact ResidualData.fourier hf J v e hT hJ hg le_rfl le_rfl hres hX
  · refine lt_of_le_of_lt ?_ hc
    change (∫ y in Bᶜ, D y ∂(Q : Measure Y)) ≤ weight f^2*C₂ at bD
    gcongr


section Physical
open scoped ComplexConjugate
variable {Ω : Type*} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
    (φ : UnitTorusMollifier) (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (i : Cutoff) (c η : ℝ)

/-- The upper-half-plane observable of the original physical operator. -/
def physicalZ (f : UnitTorusL2) (y : Ω) : ℂ :=
  ⟪f, fixedMassShiftedInverseVersion 1 zero_lt_one i.strength i.ε (c-1)
    ((η : ℂ)*Complex.I) (φ.sample W i.ε y) f⟫_ℂ

theorem physicalZ_measurable (f : UnitTorusL2) : Measurable (physicalZ φ W i c η f) := by
  have hh : Continuous (fun A : UnitTorusOperator => ⟪f,A f⟫_ℂ) := by fun_prop
  exact hh.measurable.comp ((measurable_fixedMassShiftedInverseVersion 1 zero_lt_one
    i.strength i.ε (c-1) ((η : ℂ)*Complex.I)).comp (φ.measurable_sample W i.ε))

def physicalResidual (ω : ℝ) (p : UnitTorusDomain) (y : Ω) : UnitTorusL2 :=
  fixedMassOperator 1 i.strength i.ε (c-1) (φ.sample W i.ε y) p -
    (ω : ℂ) • (p : UnitTorusL2)

theorem ResidualData.physical {ω G : ℝ} (hη : 0 < η) (hg : 2*G ≤ |ω|)
    (f : UnitTorusL2) (p : UnitTorusDomain) (y : Ω) :
    ResidualData 1 η G f (physicalZ φ W i c η f y)
      (‖f - (p : UnitTorusL2)‖^2) (‖physicalResidual φ W i c ω p y‖^2) := by
  let ξ := φ.sample W i.ε y
  let A := fixedMassOperator 1 i.strength i.ε (c-1) ξ
  let L := fixedMassShiftedInverseVersion 1 zero_lt_one i.strength i.ε (c-1)
    ((η : ℂ)*Complex.I) ξ
  have hr : ∀ x, conj (ξ x) = ξ x := fun x => Complex.conj_eq_iff_im.mpr (φ.sample_real W i.ε y x)
  have hL := fixedMassShiftedInverseVersion_isDomainInverse 1 zero_lt_one i.strength i.ε
    (c-1) ((η : ℂ)*Complex.I) (by simpa using hη.ne') ξ hr
  have hX : A ⟨L f,hL.inDomain f⟩ - ((η : ℂ)*Complex.I) • L f = f := hL.apply_inverse f
  left
  refine ⟨ω,L f,(p : UnitTorusL2),physicalResidual φ W i c ω p y,
    hg,rfl,?_,le_rfl,le_rfl,?_⟩
  · have hh := fixedMassShiftedInverseVersion_inner_im 1 zero_lt_one i.strength i.ε (c-1)
      ((η : ℂ)*Complex.I) (by simpa using hη.ne') ξ hr f
    simpa only [physicalZ,L,ξ,Complex.mul_im,Complex.ofReal_im,Complex.ofReal_re,Complex.I_re,
      Complex.I_im,zero_mul,add_zero,mul_one] using hh
  · have hs : ⟪A ⟨L f,hL.inDomain f⟩,(p : UnitTorusL2)⟫_ℂ = ⟪L f,A p⟫_ℂ :=
      fixedMassOperator_inner_symmetric 1 i.strength i.ε (c-1) ξ hr ⟨L f,hL.inDomain f⟩ p
    rw [sub_eq_iff_eq_add.mp hX,inner_add_left,inner_smul_left,map_mul,
      Complex.conj_ofReal,Complex.conj_I] at hs
    change _ = (1:ℂ)*⟪f,(p : UnitTorusL2)⟫_ℂ -
      ⟪L f,A p - (ω : ℂ) • (p : UnitTorusL2)⟫_ℂ
    rw [inner_sub_right,inner_smul_right,← hs,one_mul]
    ring

theorem physical_lift (f : UnitTorusL2) (hη : 0 < η) :
    |M P (realEntry (inverse φ W i c) f) - M P (physicalZ φ W i c η f)| ≤
      η / coupling i.strength i.ε * boundaryGaussianFirstAbs :=
  PhysicalContour.compare i c f φ W hη

/-- Single-corrector argument for arbitrary mass in the physical scheme.
The lift bound is uniform in c and is supplied by the contour theorem. -/
theorem ResidualExit.of_physical {ω G C₁ C₂ δ : ℝ} (f : UnitTorusL2)
    (hη : 0 < η) (hG : 0 < G) (hg : 2*G ≤ |ω|) (p : Ω → UnitTorusDomain)
    (hE : Integrable (fun y => ‖f - (p y : UnitTorusL2)‖^2) (P : Measure Ω) ∧
      (∫ y, ‖f - (p y : UnitTorusL2)‖^2 ∂(P : Measure Ω)) ≤ C₁)
    (hD : Integrable (fun y => ‖physicalResidual φ W i c ω (p y) y‖^2) (P : Measure Ω) ∧
      (∫ y, ‖physicalResidual φ W i c ω (p y) y‖^2 ∂(P : Measure Ω)) ≤ C₂)
    (hc : η / coupling i.strength i.ε * boundaryGaussianFirstAbs +
      ((2*C₁ + 2*C₂/G^2)/η + 1/G*‖f‖^2) < δ) :
    ResidualExit P (inverse φ W i c) f δ := by
  refine ⟨1,η,G,physicalZ φ W i c η f,∅,fun y => ‖f - (p y : UnitTorusL2)‖^2,
    fun y => ‖physicalResidual φ W i c ω (p y) y‖^2,zero_lt_one,hη,hG,MeasurableSet.empty,
    (physicalZ_measurable φ W i c η f).aemeasurable,hE.1.integrableOn,hD.1.integrableOn,?_,?_⟩
  · exact ae_of_all _ fun y =>
      ⟨fun h => False.elim h,fun _ => ResidualData.physical φ W i c η hη hg f (p y) y⟩
  · rw [Set.compl_empty,setIntegral_univ,setIntegral_univ,measureReal_empty,add_zero]
    refine lt_of_le_of_lt (add_le_add (physical_lift φ W i c η f hη) ?_) hc
    gcongr
    · exact hE.2
    · exact hD.2

/-- Microscopic first contact. The two real error budgets are the squared
L² norms of the corrector error and its residual on the physical domain.
The scalar term is explicit, including the Gaussian constant mode. -/
def InitialResidual (f : UnitTorusL2) (δ : ℝ) : Prop :=
  ∃ (η ω G C₁ C₂ : ℝ) (p : Ω → UnitTorusDomain),
    0 < η ∧ 0 < G ∧ 2*G ≤ |ω| ∧
    (Integrable (fun y => ‖f - (p y : UnitTorusL2)‖^2) (P : Measure Ω) ∧
      (∫ y, ‖f - (p y : UnitTorusL2)‖^2 ∂(P : Measure Ω)) ≤ C₁) ∧
    (Integrable (fun y => ‖physicalResidual φ W i c ω (p y) y‖^2) (P : Measure Ω) ∧
      (∫ y, ‖physicalResidual φ W i c ω (p y) y‖^2 ∂(P : Measure Ω)) ≤ C₂) ∧
    η / coupling i.strength i.ε * boundaryGaussianFirstAbs +
      ((2*C₁ + 2*C₂/G^2)/η + 1/G*‖f‖^2) < δ

variable {φ W i c}
theorem InitialResidual.exit {δ : ℝ} (h : InitialResidual φ W i c f δ) :
    ResidualExit P (inverse φ W i c) f δ := by
  obtain ⟨η,ω,G,C₁,C₂,p,hη,hG,hg,hE,hD,hc⟩ := h
  exact ResidualExit.of_physical φ W i c η f hη hG hg p hE hD hc

end Physical

theorem ResidualExit.smallLift {δ : ℝ} (h : ResidualExit Q R f δ) : SmallLift Q R f δ := by
  obtain ⟨S,η,G,Z,B,E,D,hS,hη,hG,hB,hZ,hE,hD,hr,hc⟩ := h
  refine SmallLift.of_residual hS hη hG hB hZ ?_ hE hD ?_ hc
  · filter_upwards [hr] with y hy
    by_cases h : y ∈ B
    · simp [hy.1 h]
    · exact (hy.2 h).im_nonneg hS hη
  · filter_upwards [ae_restrict_of_ae hr, ae_restrict_mem hB.compl] with y hy hgood
    exact hy.2 hgood

/-- An upper vertex need only be realized when testing a failed continuation.
The realization and the original physical operator need no joint coupling. -/
def SampledExit (μ : Law) (f : UnitTorusL2) (δ : ℝ) : Prop :=
  ∃ (Y : Type v) (_ : MeasurableSpace Y) (Q : ProbabilityMeasure Y) (R : Y → UnitTorusOperator),
    AEMeasurable (fun y => kernel16 (R y)) (Q : Measure Y) ∧
    (Q : Measure Y).map (fun y => kernel16 (R y)) = (μ : Measure Fourier) ∧
    ResidualExit Q R f δ

theorem SampledExit.small {μ : Law} {w : Grid 4 → ℂ} {δ : ℝ}
    (h : SampledExit μ f δ) (hw : FourierForm.Bounded w)
    (hf : ∀ A : UnitTorusOperator, MatrixProbe.diag (kernel16 A) w = (⟪f,A f⟫_ℂ).re) :
    probeTest μ MatrixProbe.diag w < δ := by
  obtain ⟨Y,m,Q,R,hR,hμ,hs⟩ := h
  rw [probeTest_eq hw hf hR hμ]
  exact hs.smallLift.small

end FirstContact

open FirstContact
variable {K : Type*} (d : Model K)
    {Ω : Type v} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
    (φ : UnitTorusMollifier) (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (u : ℝ)

/-- The same mass and comparison estimates used in the bounded path,
with a cap admissibility condition at the lower end of just one strip. -/
def Through (C : ℝ) (i : Cutoff) (a : ℝ) (l : ℕ) : Prop :=
  Alive d i a l ∧ Step d C i a l ∧
    RealAxis.Mesh (lawHomeo (lawAt d φ W i a l)) (lawHomeo (lawAt d φ W i a (l+1)))
      (C * Real.exp (-d.rate * scale l))

/-- First contact at the physical cutoff or while descending through a
single strip. Only error estimates on first contact are required. -/
def PhysicalStays : Prop :=
  ∀ f : UnitTorusL2, RealProbe f → ∃ C : ℝ, 0 < C ∧
    ∀ δ > 0, ∀ᶠ j in atTop, ∀ᶠ i in Cutoff.approach u,
    (d.plan i).Safe (d.plan i).base → ∀ a,
      (¬ Alive d i a (d.last i) → InitialResidual φ W i (parameter d i a) f δ) ∧
      ∀ l, j ≤ l → l < d.last i → Alive d i a (l+1) →
        ¬ Through d φ W C i a l →
        SampledExit.{v} (lawHomeo (lawAt d φ W i a (l+1))) f δ

variable {d φ W u}

/-- The real physical first-contact estimates give the entire Fourier
probe continuation hypothesis, including its quantifier order in C, δ. -/
theorem PhysicalStays.stays (h : PhysicalStays d φ W u) : Stays d φ W u := by
  intro w hw hr
  obtain ⟨f,_,hreal,hdec,hentry⟩ := FourierForm.physical_probe hw hr
  obtain ⟨C,hC,hp⟩ := h f ⟨hreal,hdec⟩
  refine ⟨C,hC,fun δ hδ => ?_⟩
  filter_upwards [hp δ hδ] with j hj
  filter_upwards [hj] with i hi
  intro hs a
  obtain ⟨hfirst,hstep⟩ := hi hs a
  constructor
  · intro ht
    by_contra he
    have heq : probeTest (physicalLaw φ W i (parameter d i a)) MatrixProbe.diag w =
        1 - M P (realEntry (inverse φ W i (parameter d i a)) f) :=
      probeTest_eq hw hentry (kernel_measurable φ W i (parameter d i a)).aemeasurable rfl
    exact not_le.mpr (hfirst he).exit.smallLift.small (ht.trans_eq heq)
  · intro l hjl hl ha ht
    exact Classical.byContradiction fun he => not_le.mpr ((hstep l hjl hl ha he).small hw hentry) ht

end Critical.Trajectory

