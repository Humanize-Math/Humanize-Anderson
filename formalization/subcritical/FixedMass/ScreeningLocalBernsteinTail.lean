import FixedMass.LocalBernstein

/-! The finite-tilt part of the one-colour Bernstein estimate. -/

open Function MeasureTheory ProbabilityTheory Set
open scoped BigOperators

noncomputable section
namespace FixedMass

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

/-- Quadratic log-mgf control on `[-b,b]` gives a two-sided tail with
the Gaussian and linear deviation terms. -/
theorem measure_abs_ge_le_of_quadratic_mgf_on_interval [IsFiniteMeasure μ]
    (X : Ω → ℝ) {v b τ : ℝ} (hv : 0 ≤ v) (hb : 0 < b) (hτ : 0 < τ)
    (hInt : ∀ t, |t| ≤ b → Integrable (fun ω ↦ Real.exp (t * X ω)) μ)
    (hMgf : ∀ t, |t| ≤ b → mgf X μ t ≤ Real.exp (v * t ^ 2 / 2)) :
    μ.real {ω | Real.sqrt (2 * v * τ) + 2 * τ / b ≤ |X ω|} ≤ 2 * Real.exp (-τ) := by
  let a := Real.sqrt (2 * v * τ) + 2 * τ / b
  have ha : 0 < a := add_pos_of_nonneg_of_pos (Real.sqrt_nonneg _)
    (div_pos (mul_pos (by norm_num) hτ) hb)
  let s := 2 * τ / a
  have hs : 0 < s := div_pos (mul_pos (by norm_num) hτ) ha
  have hsBound : |s| ≤ b := by
    rw [abs_of_pos hs]
    apply (div_le_iff₀ ha).mpr
    calc
      2 * τ = b * (2 * τ / b) := by field_simp [hb.ne']
      _ ≤ b * a := mul_le_mul_of_nonneg_left
        (le_add_of_nonneg_left (Real.sqrt_nonneg _)) hb.le
  have hsA : s * a = 2 * τ := div_mul_cancel₀ _ ha.ne'
  have hVar : v * s ^ 2 / 2 ≤ τ := by
    rw [show v * s ^ 2 / 2 = τ * ((2 * v * τ) / a ^ 2) by
      dsimp only [s]
      ring]
    have hSq : 2 * v * τ ≤ a ^ 2 := by
      rw [← Real.sq_sqrt (show 0 ≤ 2 * v * τ by positivity)]
      exact pow_le_pow_left₀ (Real.sqrt_nonneg _) (le_add_of_nonneg_right (by positivity)) _
    exact mul_le_of_le_one_right hτ.le ((div_le_one (sq_pos_of_pos ha)).2 hSq)
  have hExp : Real.exp (-s * a) * Real.exp (v * s ^ 2 / 2) ≤ Real.exp (-τ) := by
    rw [← Real.exp_add, Real.exp_le_exp, neg_mul, hsA]
    linarith
  have hPos : μ.real {ω | a ≤ X ω} ≤ Real.exp (-τ) :=
    ((measure_ge_le_exp_mul_mgf a hs.le (hInt s hsBound)).trans
      (mul_le_mul_of_nonneg_left (hMgf s hsBound) (Real.exp_pos _).le)).trans hExp
  have hsBoundNeg : |-s| ≤ b := by simpa only [abs_neg] using hsBound
  have hNeg : μ.real {ω | X ω ≤ -a} ≤ Real.exp (-τ) := by
    have h := (measure_le_le_exp_mul_mgf (-a) (neg_nonpos.mpr hs.le) (hInt (-s) hsBoundNeg)).trans
      (mul_le_mul_of_nonneg_left (hMgf (-s) hsBoundNeg) (Real.exp_pos _).le)
    simpa only [neg_neg, mul_neg, ← neg_mul, neg_sq] using h.trans (by
      simpa only [neg_neg, mul_neg, ← neg_mul, neg_sq] using hExp)
  change μ.real {ω | a ≤ |X ω|} ≤ _
  rw [show {ω | a ≤ |X ω|} = {ω | a ≤ X ω} ∪ {ω | X ω ≤ -a} by
    ext ω
    simp [le_abs, le_neg]]
  exact (measureReal_union_le _ _).trans ((add_le_add hPos hNeg).trans_eq (by ring))

/-- The excess contributions on one colour satisfy the finite-tilt
Bernstein bound with their individual variance parameters. -/
theorem weighted_independent_cells_local_tail {I : Type*} [Fintype I] [IsFiniteMeasure μ]
    (X : I → Ω → ℝ) (hMeas : ∀ i, Measurable (X i)) (hInd : iIndepFun X μ)
    (w v : I → ℝ) (hv : ∀ i, 0 ≤ v i)
    {b W τ : ℝ} (hb : 0 < b) (hW : 0 < W) (hτ : 0 < τ)
    (hCoeff : ∀ i, |w i| ≤ W)
    (hInt : ∀ i s, |s| ≤ b → Integrable (fun ω ↦ Real.exp (s * X i ω)) μ)
    (hMgf : ∀ i s, |s| ≤ b → mgf (X i) μ s ≤ Real.exp (v i * s ^ 2 / 2)) :
    μ.real {ω | Real.sqrt (2 * (∑ i, w i ^ 2 * v i) * τ) + 2 * τ / (b / W) ≤
      |∑ i, w i * X i ω|} ≤ 2 * Real.exp (-τ) := by
  have hV : 0 ≤ ∑ i, w i ^ 2 * v i :=
    Finset.sum_nonneg fun i _ ↦ mul_nonneg (sq_nonneg _) (hv i)
  refine measure_abs_ge_le_of_quadratic_mgf_on_interval _ hV (div_pos hb hW) hτ ?_
    (fun s hs ↦ weighted_independent_cells_local_mgf X hMeas hInd w v hW hCoeff hs hMgf)
  intro s hs
  let Z (i : I) (ω : Ω) := w i * X i ω
  have hZ : iIndepFun Z μ := hInd.comp (fun i a ↦ w i * a) (fun _ ↦ measurable_const.mul measurable_id)
  have hInt' (i : I) : Integrable (fun ω ↦ Real.exp (s * Z i ω)) μ := by
    have hS : |s * w i| ≤ b := by
      rw [abs_mul]
      exact (mul_le_mul_of_nonneg_left (hCoeff i) (abs_nonneg _)).trans ((le_div_iff₀ hW).mp hs)
    simpa only [Z, mul_assoc] using hInt i (s * w i) hS
  simpa only [Finset.sum_apply, Z] using
    hZ.integrable_exp_mul_sum (fun i ↦ (hMeas i).const_mul _) (s := Finset.univ) (fun i _ ↦ hInt' i)

end FixedMass
