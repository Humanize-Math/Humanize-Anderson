import Critical.ShortQuarter
/-!
Both external tests are moved through the quarter heat before
applying the spatial cumulant estimates. The resulting operator H
is positive and has a uniformly bounded scaled Fourier mass.
-/
noncomputable section
namespace Critical.ShortTest.HeatVectors
open PAM4D FixedMass Modes RealAxis RealAxis.HeatSymbol MeasureTheory
open scoped FixedMass InnerProductSpace ComplexConjugate
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 420000
set_option synthInstance.maxHeartbeats 120000



variable {w M : ℝ} (hw : 0 < w) (hM : 0 < M) (z : Record.Box)

def strippedSymbol (w M : ℝ) (z : Record.Box) (k : Grid 4) :=
  price w z k ^ 2 * kernel w M z k

include hw hM in
theorem stripped_coeff_pos (k : Grid 4) : 0 < strippedSymbol w M z k :=
  mul_pos (sq_pos_of_pos (Real.exp_pos _)) (J_coeff_pos hw hM z k)

include hw hM in
private theorem stripped_bound (k : Grid 4) :
    ‖(strippedSymbol w M z k : ℂ)‖ ≤ traceC/w^4 := by
  rw [Complex.norm_real,Real.norm_of_nonneg (stripped_coeff_pos hw hM z k).le,
    le_div_iff₀ (by positivity : 0 < w^4),mul_comm]
  simpa only [Finset.sum_singleton,strippedSymbol,mul_assoc] using
    kernel_trace hw z {k} M

def stripped : UnitTorusOperator :=
  torusFourierMultiplier (fun k => (strippedSymbol w M z k : ℂ))
    (div_nonneg traceC_nonneg (by positivity)) (stripped_bound hw hM z)

theorem stripped_repr (u : UnitTorusL2) (k : Grid 4) :
    (torusOperatorFourierBasis 1).repr (stripped hw hM z u) k =
      (strippedSymbol w M z k : ℂ) * (torusOperatorFourierBasis 1).repr u k :=
  by rw [stripped,torusFourierMultiplier_repr]

theorem stripped_adjoint : (stripped hw hM z).adjoint = stripped hw hM z := by
  apply ContinuousLinearMap.ext
  intro u
  apply ext_inner_right ℂ
  intro v
  rw [ContinuousLinearMap.adjoint_inner_left]
  let e := (torusOperatorFourierBasis 1).repr
  rw [← e.inner_map_map u,← e.inner_map_map (stripped hw hM z u),lp.inner_eq_tsum,lp.inner_eq_tsum]
  refine tsum_congr fun k => ?_
  change ⟪e u k,e (stripped hw hM z v) k⟫_ℂ = ⟪e (stripped hw hM z u) k,e v k⟫_ℂ
  simp only [e,stripped_repr hw hM,← smul_eq_mul,inner_smul_right,inner_smul_left,Complex.conj_ofReal]

theorem stripped_positive : (stripped hw hM z).IsPositive := by
  refine ⟨stripped_adjoint hw hM z,fun u => ?_⟩
  let e := (torusOperatorFourierBasis 1).repr
  let x := e u
  let y := e (stripped hw hM z u)
  change 0 ≤ (⟪stripped hw hM z u,u⟫_ℂ).re
  rw [← e.inner_map_map]
  have ht : HasSum (fun k : Grid 4 => ⟪y k,x k⟫_ℂ) ⟪y,x⟫_ℂ := lp.hasSum_inner _ _
  refine hasSum_le (fun k => ?_) hasSum_zero (ht.mapL Complex.reCLM)
  change 0 ≤ (⟪e (stripped hw hM z u) k,e u k⟫_ℂ).re
  simp only [e,stripped_repr hw hM,← smul_eq_mul,inner_smul_left,Complex.conj_ofReal]
  simp only [smul_eq_mul,Complex.re_ofReal_mul]
  exact mul_nonneg (stripped_coeff_pos hw hM z k).le
    ((sq_nonneg ‖x k‖).trans_eq (norm_sq_eq_re_inner (𝕜 := ℂ) (x k)))


theorem restored : quarter w z * stripped hw hM z * quarter w z = J w M z := by
  apply ContinuousLinearMap.ext
  intro u
  apply (torusOperatorFourierBasis 1).repr.injective
  ext k
  rw [ContinuousLinearMap.mul_apply,ContinuousLinearMap.mul_apply,quarter,
    torusFourierMultiplier_repr,stripped_repr,torusFourierMultiplier_repr,J_repr hw hM]
  have hp : (price w z k : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (Real.exp_pos _).ne'
  simp only [strippedSymbol,kernel,Complex.ofReal_inv,Complex.ofReal_mul,Complex.ofReal_pow]
  field_simp
  ring

variable (h₁ : w ≤ 1)

def preProfile (hw : 0 < w) (h₁ : w ≤ 1) (z : Record.Box) :=
  ((4 * Real.exp (3*w^2/4) : ℝ):ℂ) • quarter w z (quarter w z
    (ψ (half_pos hw) ((half_le_self hw.le).trans h₁) z))

theorem restore_profile : quarter w z (preProfile hw h₁ z) = ψ hw h₁ z := by
  apply (torusOperatorFourierBasis 1).repr.injective
  ext k
  rw [preProfile,map_smul,map_smul,lp.coeFn_smul,Pi.smul_apply,smul_eq_mul,quarter,
    torusFourierMultiplier_repr,torusFourierMultiplier_repr,torusFourierMultiplier_repr,
    ψ_repr,ψ_repr]
  simp only [← Complex.ofReal_mul]
  congr 1
  unfold price
  change _ = w^2 * Real.exp (-(w^2*((a z).ω k-1)))
  have he : Real.exp (3*w^2/4) * (Real.exp (w^2*(a z).ω k/4))⁻¹ *
      (Real.exp (w^2*(a z).ω k/4))⁻¹ * (Real.exp (w^2*(a z).ω k/4))⁻¹ *
      Real.exp (-((w/2)^2*((a z).ω k-1))) = Real.exp (-(w^2*((a z).ω k-1))) := by
    rw [← Real.exp_neg,← Real.exp_add,← Real.exp_add,← Real.exp_add,← Real.exp_add]
    congr 1
    ring
  rw [← he]
  rw [show matrixSymbol z.matrix k = (a z).ω k from rfl]
  ring

end Critical.ShortTest.HeatVectors
