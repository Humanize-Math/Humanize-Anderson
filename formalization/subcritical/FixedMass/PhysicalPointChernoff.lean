import Mathlib.Probability.Moments.Basic

/-! Two fixed tilts give the point-test deviation at a scale-dependent level. -/

open Filter Function MeasureTheory ProbabilityTheory Set

noncomputable section
namespace FixedMass

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

theorem integrable_exp_mul_of_ae_abs_bound [IsFiniteMeasure μ]
    {X : Ω → ℝ} (hX : AEMeasurable X μ) {B : ℝ} (hB : ∀ᵐ ω ∂μ, |X ω| ≤ B)
    (t : ℝ) : Integrable (fun ω ↦ Real.exp (t*X ω)) μ := by
  have hM : AEMeasurable (fun ω ↦ Real.exp (t*X ω)) μ :=
    Real.continuous_exp.measurable.comp_aemeasurable (hX.const_mul t)
  refine Integrable.of_mem_Icc 0 (Real.exp (|t| * B)) hM ?_
  filter_upwards [hB] with ω hb
  refine ⟨(Real.exp_pos _).le,Real.exp_le_exp.mpr ?_⟩
  exact (le_abs_self _).trans (by rw [abs_mul]; exact mul_le_mul_of_nonneg_left hb (abs_nonneg _))

theorem measureReal_abs_ge_point_of_two_cgf [IsFiniteMeasure μ]
    (X : Ω → ℝ) {K L z : ℝ} (hK : 0 ≤ K) (hL : 0 < L) (hz : 0 < z)
    (hInt : ∀ t, Integrable (fun ω ↦ Real.exp (t*X ω)) μ) :
    let θ := 1/(16*(1+K))
    Real.log (mgf X μ (θ*L*z)) ≤ (K*θ^2)*(L*z^2) →
    Real.log (mgf X μ ((-θ)*L*z)) ≤ (K*(-θ)^2)*(L*z^2) →
    μ.real {ω | z/8 ≤ |X ω|} ≤ 2*Real.exp (-(θ/16)*(L*z^2)) := by
  intro θ hPos hNeg
  have hDen : 0 < 16*(1+K) := by positivity
  have hθ : 0 < θ := one_div_pos.mpr hDen
  have hθD : θ*(16*(1+K)) = 1 := div_mul_cancel₀ _ hDen.ne'
  have hKθ : K*θ ≤ 1/16 := by
    have h := mul_nonneg hθ.le (show (0:ℝ) ≤ 1 from zero_le_one)
    nlinarith only [hθD,h]
  have hRate : K*θ^2 ≤ θ/16 :=
    (show K*θ^2 = (K*θ)*θ by ring).trans_le
      ((mul_le_mul_of_nonneg_right hKθ hθ.le).trans_eq (by ring))
  have hCost : (K*θ^2)*(L*z^2) ≤ (θ/16)*(L*z^2) :=
    mul_le_mul_of_nonneg_right hRate (by positivity)
  have hUp : μ.real {ω | z/8 ≤ X ω} ≤ Real.exp (-(θ/16)*(L*z^2)) := by
    refine (measure_ge_le_exp_cgf (z/8) (by positivity) (hInt (θ*L*z))).trans
      (Real.exp_le_exp.mpr ?_)
    change -(θ*L*z)*(z/8)+Real.log (mgf X μ (θ*L*z)) ≤ _
    linarith only [hPos,hCost]
  have hDown : μ.real {ω | X ω ≤ -(z/8)} ≤ Real.exp (-(θ/16)*(L*z^2)) := by
    have ht : (-θ)*L*z ≤ 0 := mul_nonpos_of_nonpos_of_nonneg
      (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hθ.le) hL.le) hz.le
    refine (measure_le_le_exp_cgf (-(z/8)) ht (hInt ((-θ)*L*z))).trans
      (Real.exp_le_exp.mpr ?_)
    change -((-θ)*L*z)*(-(z/8))+Real.log (mgf X μ ((-θ)*L*z)) ≤ _
    rw [neg_sq] at hNeg
    linarith only [hNeg,hCost]
  rw [show {ω | z/8 ≤ |X ω|} = {ω | z/8 ≤ X ω} ∪ {ω | X ω ≤ -(z/8)} by
    ext ω
    simp only [mem_setOf_eq,mem_union,le_abs,le_neg]]
  exact (measureReal_union_le _ _).trans ((add_le_add hUp hDown).trans_eq (by ring))

end FixedMass
