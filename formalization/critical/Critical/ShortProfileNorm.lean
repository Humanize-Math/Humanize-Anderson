import Critical.ShortStrip

/-! The L² norm of the preimage of the test under one quarter
heat step is bounded uniformly in the torus size. -/
noncomputable section
namespace Critical.ShortTest.HeatVectors
open PAM4D FixedMass Modes RealAxis RealAxis.HeatSymbol MeasureTheory
open scoped FixedMass InnerProductSpace ENNReal ComplexConjugate
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 420000
set_option synthInstance.maxHeartbeats 120000



theorem preProfile_bound {w : ℝ} (hw : 0 < w) (h₁ : w ≤ 1) (z : Record.Box) :
    ‖preProfile hw h₁ z‖ ≤ Real.exp 1*Real.sqrt traceC := by
  let v := preProfile hw h₁ z
  let e := (torusOperatorFourierBasis 1).repr
  have hh : HasSum (fun k : Grid 4 => ‖e v k‖^2) (‖v‖^2) := by
    simpa only [ENNReal.toReal_ofNat,Real.rpow_two,LinearIsometryEquiv.norm_map] using
      lp.hasSum_norm (by norm_num : (0:ℝ) < (2:ℝ≥0∞).toReal) (e v)
  have he (k : Grid 4) : ‖e v k‖^2 ≤
      Real.exp 1 ^ 2 * (w^4 * Real.exp (-(w^2*matrixSymbol z.matrix k/2))) := by
    have hu := ψ_repr hw h₁ z k
    rw [← restore_profile hw z h₁,quarter,torusFourierMultiplier_repr] at hu
    have hx : 0 < (a z).ω k := (a z).pos k
    have hp : 0 < price w z k := Real.exp_pos _
    have ht := congrArg norm hu
    rw [norm_mul,Complex.norm_real,Real.norm_of_nonneg (inv_nonneg.mpr hp.le),
      Complex.norm_real,Real.norm_of_nonneg (by positivity),inv_mul_eq_div,
      div_eq_iff hp.ne',mul_comm _ (price w z k)] at ht
    unfold e v
    rw [ht,price,show matrixSymbol z.matrix k = (a z).ω k from rfl]
    rw [show (Real.exp (w^2*(a z).ω k/4) * (w^2 * Real.exp (-(w^2*((a z).ω k-1)))))^2 =
        w^4 * (Real.exp (w^2*(a z).ω k/4) * Real.exp (-(w^2*((a z).ω k-1))))^2 by ring,
      mul_left_comm (Real.exp 1 ^ 2)]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    rw [← Real.exp_add,← Real.exp_nat_mul,← Real.exp_nat_mul,← Real.exp_add,Real.exp_le_exp]
    push_cast
    linarith only [mul_nonneg (sq_nonneg w) hx.le,pow_le_one₀ hw.le h₁ (n := 2)]
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow,Real.sq_sqrt traceC_nonneg]
  apply le_of_tendsto hh
  refine .of_forall fun I => ?_
  have hi := mul_le_mul_of_nonneg_left (heat_trace.choose_spec.2 (sq_pos_of_pos hw) z I)
    (sq_nonneg (Real.exp 1))
  rw [Finset.mul_sum,Finset.mul_sum,show (w^2)^2 = w^4 by ring] at hi
  exact (Finset.sum_le_sum fun k _ => he k).trans hi

end Critical.ShortTest.HeatVectors
