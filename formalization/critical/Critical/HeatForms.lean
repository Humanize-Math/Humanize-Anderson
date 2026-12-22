import Critical.HeatIntegral

/-!
The linear and quadratic observations are controlled by Fourier
coefficients of the input after a quarter of a heat step. This works
uniformly on the expanding torus, even as the upper time tends to
infinity.
-/
noncomputable section
namespace Critical.ShortTest.HeatVectors
open PAM4D FixedMass MeasureTheory Modes Filter
open scoped FixedMass InnerProductSpace
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 1300000
private abbrev e := (torusOperatorFourierBasis 1).repr

private theorem finite_bound {u v : UnitTorusL2} {C : ℝ}
    (h : ∀ I : Finset (Grid 4), ∑ k ∈ I, ‖e u k‖ * ‖e v k‖ ≤ C) :
    |(⟪u,v⟫_ℂ).re| ≤ C := by
  have hh : HasSum (fun k : Grid 4 => ⟪e u k,e v k⟫_ℂ) ⟪e u,e v⟫_ℂ := lp.hasSum_inner _ _
  rw [← e.inner_map_map u v]
  refine (Complex.abs_re_le_norm _).trans (le_of_tendsto hh.norm (.of_forall fun I => ?_))
  exact (norm_sum_le _ _).trans ((Finset.sum_le_sum (fun k _ => norm_inner_le_norm _ _)).trans (h I))

def Input (w : ℝ) (z : Record.Box) (v : UnitTorusL2) (B : ℝ) : Prop :=
  ∀ k, ‖e v k‖ ≤ w^2*price w z k*B

variable {w M B : ℝ} {z : Record.Box} {v : UnitTorusL2}

theorem Input.quadratic (h : Input w z v B) (hw : 0 < w) (hM : 0 < M) :
    |(⟪v,J w M z v⟫_ℂ).re| ≤ traceC*B^2 := by
  apply finite_bound
  intro I
  refine (Finset.sum_le_sum ?_).trans ((Finset.sum_mul I
    (fun k => w^4*price w z k^2*kernel w M z k) (B^2)).symm.trans_le
      (mul_le_mul_of_nonneg_right (kernel_trace hw z I M) (sq_nonneg _)))
  intro k _
  have ht : 0 < kernel w M z k := J_coeff_pos hw hM z k
  change ‖e v k‖ * ‖(torusOperatorFourierBasis 1).repr (J w M z v) k‖ ≤ _
  rw [J_repr hw hM,norm_mul,Complex.norm_real]
  change ‖e v k‖ * (‖kernel w M z k‖ * ‖e v k‖) ≤ _
  rw [Real.norm_of_nonneg ht.le,mul_left_comm,← sq]
  exact (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) (h k) 2)
    ht.le).trans_eq (by ring)

theorem Input.first (h : Input w z v B) (hw : 0 < w) (h₁ : w ≤ 1) (hb : 0 ≤ B) :
    |(⟪ψ hw h₁ z,v⟫_ℂ).re| ≤ Real.exp 1*traceC*B := by
  apply finite_bound
  intro I
  have ht := heat_trace.choose_spec.2 (sq_pos_of_pos hw) z I
  rw [← pow_mul,show (2:ℕ)*2 = 4 by decide] at ht
  change _ ≤ Real.exp 1 * traceC * B
  rw [mul_right_comm]
  rw [Finset.mul_sum] at ht
  have hr := mul_le_mul_of_nonneg_left ht (by positivity : 0 ≤ Real.exp 1*B)
  rw [Finset.mul_sum] at hr
  refine (Finset.sum_le_sum ?_).trans hr
  intro k _
  have ha : 0 < matrixSymbol z.matrix k := (a z).pos k
  refine (mul_le_mul_of_nonneg_left (h k) (norm_nonneg _)).trans ?_
  change ‖(torusOperatorFourierBasis 1).repr (ψ hw h₁ z) k‖ *
    (w^2*Real.exp (w^2*matrixSymbol z.matrix k/4)*B) ≤
    Real.exp 1*B * (w^4*Real.exp (-(w^2*matrixSymbol z.matrix k/2)))
  rw [ψ_repr,Complex.norm_real,Real.norm_of_nonneg (by positivity)]
  have he : Real.exp (-(w^2*(matrixSymbol z.matrix k-1))) *
      Real.exp (w^2*matrixSymbol z.matrix k/4) ≤
      Real.exp 1 * Real.exp (-(w^2*matrixSymbol z.matrix k/2)) := by
    rw [← Real.exp_add,← Real.exp_add,Real.exp_le_exp]
    linarith only [mul_nonneg (sq_nonneg w) ha.le,pow_le_one₀ hw.le h₁ (n := 2)]
  linarith only [mul_le_mul_of_nonneg_left he (by positivity : 0 ≤ w^4*B)]

end Critical.ShortTest.HeatVectors
