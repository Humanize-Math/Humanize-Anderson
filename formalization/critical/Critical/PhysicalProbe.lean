import Critical.FourierForm

/-!
Physical interpretation of the probes in §12.4. A bounded Fourier
sequence becomes an L² vector after the prescribed damping. Its
coefficients are absolutely summable even after the order-16 weight.
For flip-invariant sequences the vector is real almost everywhere.
On actual operators the mixed probe is exactly the matrix element.
-/

noncomputable section
namespace Critical.FourierForm
open PAM4D FixedMass MeasureTheory ProbeCoefficients
open scoped ENNReal FixedMass InnerProductSpace ComplexConjugate
local instance : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 700000

variable {a b w : Grid 4 → ℂ}

private theorem frequency_nonneg (k : Grid 4) : 0 ≤ frequency k :=
  Finset.sum_nonneg fun _ _ => sq_nonneg _

theorem weighted_probe (hw : Bounded w) :
    Summable fun k : Grid 4 =>
      (1 + frequency k) ^ (8 : ℕ) * ‖(damp k : ℂ) * w k‖ := by
  obtain ⟨C,hC,h⟩ := hw
  refine ((weighted_grid (show (0:ℝ) < 12 by norm_num)).mul_right C).of_nonneg_of_le
    (fun k => mul_nonneg (pow_nonneg (by linarith [frequency_nonneg k]) _) (norm_nonneg _))
    (fun k => ?_)
  have hp : 0 < 1 + frequency k := by linarith [frequency_nonneg k]
  rw [norm_mul,Complex.norm_real,Real.norm_of_nonneg (damp_pos _).le,← mul_assoc,
    show -(12:ℝ)-2 = -((14:ℕ):ℝ) by norm_num,Real.rpow_neg hp.le,Real.rpow_natCast]
  have he : (1+frequency k)^8 * damp k = ((1+frequency k)^14)⁻¹ := by
    unfold damp
    rw [show (22:ℕ) = 8+14 by decide,pow_add,mul_inv]
    field_simp
  rw [he]
  exact mul_le_mul_of_nonneg_left (h _) (by positivity)

/-- Construction in the normalized torus Fourier basis. -/
theorem exists_probe (hw : Bounded w) :
    ∃ f : UnitTorusL2, ∀ k, (torusOperatorFourierBasis 1).repr f k =
      (damp k : ℂ) * w k := by
  let c (k : Grid 4) := (damp k : ℂ) * w k
  have hs : Summable (fun k => ‖c k‖) := by
    apply (weighted_probe hw).of_nonneg_of_le (fun _ => norm_nonneg _)
    intro k
    exact le_mul_of_one_le_left (norm_nonneg _) (one_le_pow₀ (by linarith [frequency_nonneg k]))
  have hl : Memℓp c 1 := memℓp_gen (by simpa using hs)
  let x : lp (fun _ : Grid 4 => ℂ) 2 := ⟨c,hl.of_exponent_ge (by norm_num)⟩
  refine ⟨(torusOperatorFourierBasis 1).repr.symm x,fun k => ?_⟩
  rw [LinearIsometryEquiv.apply_symm_apply]

theorem probe_real {f : UnitTorusL2} (hr : flip w = w)
    (hf : ∀ k, (torusOperatorFourierBasis 1).repr f k = (damp k : ℂ) * w k) :
    ∀ᵐ z ∂(volume : Measure UnitTorus), (f z).im = 0 := by
  have hj : unitTorusL2Conjugation f = f := by
    apply (torusOperatorFourierBasis 1).repr.injective
    ext k
    have hc := unitTorusL2Conjugation_inner (torusOperatorMode 1 (-k)) f
    rw [unitTorusL2Conjugation_mode,neg_neg] at hc
    have hv (l : Grid 4) : ⟪torusOperatorMode 1 l, f⟫_ℂ = (damp l : ℂ) * w l := by
      simpa only [HilbertBasis.repr_apply_apply,torusOperatorFourierBasis_apply] using hf l
    have hd : damp (-k) = damp k := by
      simp only [damp,frequency,gridPoint,Pi.neg_apply,Int.cast_neg,mul_neg,neg_sq]
    have he : conj (w (-k)) = w k := congrFun hr k
    rw [hf,HilbertBasis.repr_apply_apply,torusOperatorFourierBasis_apply,
      hc,hv,hd,map_mul,Complex.conj_ofReal,he]
  filter_upwards [unitTorusL2Conjugation_coe f] with z hz
  rw [hj] at hz
  have hi := congrArg Complex.im hz
  rw [Complex.conj_im] at hi
  linarith only [hi]

private theorem matrix_factor (k : Mode) (R : UnitTorusOperator) (A B : ℂ) :
    conj A * B * (multiplier k : ℂ) * kernel16 R k =
      conj ((damp k.1 : ℂ) * A) *
        (((damp k.2 : ℂ) * B) * torusOperatorKernelCoeff R k.1 k.2) := by
  have he : energy k ^ (8 : ℕ) = (factor 16 k)⁻¹ := by
    have hp := zero_lt_one.trans_le (energy_ge k)
    rw [factor,Real.sqrt_eq_rpow,← Real.rpow_mul hp.le,
      show (-16:ℝ) * (1/2) = -((8:ℕ):ℝ) by norm_num,
      Real.rpow_neg hp.le,inv_inv,Real.rpow_natCast]
  rw [multiplier,he,kernel16_apply,map_mul,Complex.conj_ofReal,
    Complex.ofReal_mul,Complex.ofReal_mul,Complex.ofReal_inv]
  have hp := Complex.ofReal_ne_zero.mpr (factor_pos 16 k).ne'
  field_simp
  ring

/-- Absolute summability permits row-wise application of the bounded
operator, followed by Parseval. The result holds for every complex
bounded operator, even if it is not Hilbert–Schmidt. -/
theorem val_operator (ha : Bounded a) (hb : Bounded b) {f g : UnitTorusL2}
    (hf : ∀ k, (torusOperatorFourierBasis 1).repr f k = (damp k : ℂ) * a k)
    (hg : ∀ k, (torusOperatorFourierBasis 1).repr g k = (damp k : ℂ) * b k)
    (R : UnitTorusOperator) :
    val a b (kernel16 R) = ⟪f,R g⟫_ℂ := by
  let e := torusOperatorFourierBasis 1
  have hr (k : Grid 4) :
      (∑' l : Grid 4, e.repr g l * torusOperatorKernelCoeff R k l) =
        ⟪e k,R g⟫_ℂ := by
    let T := (innerSL ℂ (e k)).comp R
    have h := ((e.hasSum_repr g).mapL T).tsum_eq
    simpa only [T,e,map_smul,ContinuousLinearMap.comp_apply,torusOperatorFourierBasis_apply,
      smul_eq_mul,torusOperatorKernelCoeff,innerSL_apply] using h
  rw [val,(summable ha hb (kernel16 R)).tsum_prod]
  refine (tsum_congr fun k => ?_).trans (e.tsum_inner_mul_inner f (R g))
  rw [← hr,← tsum_mul_left]
  refine tsum_congr fun l => ?_
  rw [matrix_factor,← inner_conj_symm,← HilbertBasis.repr_apply_apply]
  unfold e
  rw [hf,hg]

/-- Every flip-invariant bounded probe has a deterministic real test
vector with the required order-16 Fourier decay. -/
theorem physical_probe (hw : Bounded w) (hr : flip w = w) :
    ∃ f : UnitTorusL2,
      (∀ k, (torusOperatorFourierBasis 1).repr f k = (damp k : ℂ) * w k) ∧
      (∀ᵐ z ∂(volume : Measure UnitTorus), (f z).im = 0) ∧
      (Summable fun k : Grid 4 =>
        (1 + frequency k) ^ (8 : ℕ) * ‖(torusOperatorFourierBasis 1).repr f k‖) ∧
      ∀ R : UnitTorusOperator, (val w w (kernel16 R)).re = (⟪f,R f⟫_ℂ).re := by
  obtain ⟨f,hf⟩ := exists_probe hw
  refine ⟨f,hf,probe_real hr hf,?_,fun R => congrArg Complex.re (val_operator hw hw hf hf R)⟩
  simp_rw [hf]
  exact weighted_probe hw

end Critical.FourierForm
