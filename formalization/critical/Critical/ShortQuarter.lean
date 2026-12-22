import Critical.HeatInput
import Critical.ShortScale
import FixedMass.ScreeningCorrectionKernel

/-! Removing a quarter heat from the change of screening mass
on either side, with a bound independent of the two radii. -/
noncomputable section
namespace Critical.ShortTest.HeatVectors
open PAM4D FixedMass Modes RealAxis RealAxis.HeatSymbol MeasureTheory
open scoped FixedMass InnerProductSpace ComplexConjugate
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 420000
set_option synthInstance.maxHeartbeats 120000


theorem quarter_norm (w : ℝ) (z : Record.Box) : ‖quarter w z‖ ≤ 1 :=
  torusFourierMultiplier_norm_le _ _ _

theorem quarter_adjoint (w : ℝ) (z : Record.Box) : (quarter w z).adjoint = quarter w z := by
  apply ContinuousLinearMap.ext
  intro u
  apply ext_inner_right ℂ
  intro v
  rw [ContinuousLinearMap.adjoint_inner_left]
  let e := (torusOperatorFourierBasis 1).repr
  rw [← e.inner_map_map u,← e.inner_map_map (quarter w z u),lp.inner_eq_tsum,lp.inner_eq_tsum]
  refine tsum_congr fun k => ?_
  change ⟪e u k,e (quarter w z v) k⟫_ℂ = ⟪e (quarter w z u) k,e v k⟫_ℂ
  simp only [e,quarter,torusFourierMultiplier_repr,← smul_eq_mul,inner_smul_right,
    inner_smul_left,Complex.conj_ofReal]

variable {w M : ℝ} (hw : 0 < w) (hM : 1 ≤ M) (z : Record.Box)

include hw in
theorem quarter_K : quarter w z * K w z = K w z * quarter w z := by
  apply ContinuousLinearMap.ext
  intro u
  apply (torusOperatorFourierBasis 1).repr.injective
  ext k
  rw [ContinuousLinearMap.mul_apply,ContinuousLinearMap.mul_apply,quarter,
    torusFourierMultiplier_repr,K_repr hw,K_repr hw,torusFourierMultiplier_repr,
    mul_left_comm]

include hw in
theorem quarter_four : quarter w z ^ 4 = P w z := by
  apply ContinuousLinearMap.ext
  intro u
  apply (torusOperatorFourierBasis 1).repr.injective
  ext k
  rw [show quarter w z ^ 4 = quarter w z ^ 2 * quarter w z ^ 2 from
      pow_add (quarter w z) 2 2,sq]
  simp only [ContinuousLinearMap.mul_apply,P_repr hw,quarter,torusFourierMultiplier_repr]
  simp only [← mul_assoc,← Complex.ofReal_mul]
  have he : (price w z k)⁻¹ * (price w z k)⁻¹ * (price w z k)⁻¹ * (price w z k)⁻¹ =
      freeHeatSymbol (w^2) (matrixSymbol z.matrix k) := by
    change _ = freeHeatSymbol (w^2) ((a z).ω k)
    unfold price freeHeatSymbol
    rw [← Real.exp_neg,← Real.exp_add,← Real.exp_add,← Real.exp_add]
    congr 1
    ring
  rw [he]

include hw hM in
theorem upper_norm : ‖K' w M z‖ ≤ M^2 := by
  have hp := mul_pos (zero_lt_one.trans_le hM) hw
  refine (norm_smul_le (((w^2)⁻¹:ℝ):ℂ) ((a z).shortGreen (-Real.log (M*w)))).trans ?_
  rw [Complex.norm_real,Real.norm_of_nonneg (by positivity)]
  have he : ‖(a z).shortGreen (-Real.log (M*w))‖ ≤ (M*w)^2 := by
    exact (torusFourierMultiplier_norm_le _ _ _).trans_eq (time_eq hp)
  refine (mul_le_mul_of_nonneg_left he (by positivity : 0 ≤ (w^2)⁻¹)).trans_eq ?_
  field_simp
  exact mul_pow _ _ _

include hw in
theorem green_norm : ‖K w z‖ ≤ 1 := by
  simpa only [K,K',one_mul,one_pow] using upper_norm hw (le_refl (1:ℝ)) z


variable {s : ℝ} (hs : w^2 ≤ time s)

private def part (w s : ℝ) (z : Record.Box) (k : Grid 4) :=
  w^2 * correctionSymbol (time s) ((a z).ω k) * price w z k

include hs in
private theorem part_bound (k : Grid 4) : ‖(part w s z k : ℂ)‖ ≤ 2 := by
  have ht := time_pos s
  have hx := (a z).pos k
  have hc := (correctionSymbol_pos ht hx).le
  have hp : 0 ≤ price w z k := (Real.exp_pos _).le
  rw [part,Complex.norm_real,Real.norm_of_nonneg (by positivity)]
  have he := mul_le_mul hs (correctionSymbol_le_halfHeat ht hx) hc ht.le
  rw [← mul_assoc,mul_div_cancel₀ _ ht.ne'] at he
  refine (mul_le_mul_of_nonneg_right he hp).trans ?_
  rw [mul_assoc,freeHeatSymbol,price,← Real.exp_add]
  apply mul_le_of_le_one_right (by norm_num)
  rw [Real.exp_le_one_iff]
  linarith only [mul_le_mul_of_nonneg_right hs hx.le,mul_nonneg ht.le hx.le]

def piece (z : Record.Box) (hs : w^2 ≤ time s) : UnitTorusOperator :=
  torusFourierMultiplier (fun k => (part w s z k : ℂ)) (by norm_num : (0:ℝ) ≤ 2)
    (part_bound z hs)

theorem piece_norm : ‖piece z hs‖ ≤ 2 := torusFourierMultiplier_norm_le _ _ _

theorem piece_identity :
    piece z hs * quarter w z = ((w^2:ℝ):ℂ) • (a z).L s ∧
    quarter w z * piece z hs = ((w^2:ℝ):ℂ) • (a z).L s := by
  have hp (k) : price w z k ≠ 0 := (Real.exp_pos _).ne'
  constructor <;> apply ContinuousLinearMap.ext <;> intro u <;>
    apply (torusOperatorFourierBasis 1).repr.injective <;> ext k
  all_goals
    simp only [ContinuousLinearMap.mul_apply,ContinuousLinearMap.smul_apply,map_smul,
      lp.coeFn_smul,Pi.smul_apply,smul_eq_mul,piece,quarter,L,torusFourierMultiplier_repr,
      part,Complex.ofReal_mul,Complex.ofReal_inv]
    have ht : (price w z k : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (hp k)
    field_simp
    ring

end Critical.ShortTest.HeatVectors
