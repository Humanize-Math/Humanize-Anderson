import Critical.AnnulusFreePhase

/-! Scale-correct first and second translation moduli on the L² column
before evaluation. Each difference uses a disjoint part of the heat time. -/
noncomputable section
namespace Critical.Tangent.FreeSum.Weight
open PAM4D FixedMass MeasureTheory
open scoped ENNReal FixedMass InnerProductSpace ComplexConjugate
local instance annularMeshSmoothFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 480000

variable {r : ℝ} (hr : 0 < r)
local notation "E" => torusOperatorFourierBasis 1

def smooth (h : 0 < r) := torusFourierHeat (L:=1) (r^2/512)
  (div_nonneg (pow_nonneg h.le _) (by norm_num))

theorem shift_coeff (x : UnitTorus) (u : UnitTorusL2) (k : Grid 4) :
    (E).repr (shift x u) k = (torusOperatorModeFn 1 k x - 1) * (E).repr u k := by
  simp only [shift,map_sub,lp.coeFn_sub,Pi.sub_apply,tr_coeff,sub_one_mul]

theorem commute (x : UnitTorus) (u : UnitTorusL2) :
    shift x (smooth hr u) = smooth hr (shift x u) := by
  apply (E).repr.injective
  ext k
  rw [shift_coeff,smooth,torusFourierHeat_repr,torusFourierHeat_repr,shift_coeff,mul_left_comm]

theorem smooth_bound (u : UnitTorusL2) : ‖smooth hr u‖ ≤ ‖u‖ :=
  ((smooth hr).le_opNorm _).trans (mul_le_of_le_one_left (norm_nonneg _)
    (torusFourierMultiplier_norm_le _ _ _))

include hr in
theorem mode_bound (x : UnitTorus) (k : Grid 4) :
    ‖(torusOperatorModeFn 1 k x - 1) * torusHeatSymbol 1 (r^2/512) k‖ ≤
      128*‖x‖/r := by
  have hf : 0 ≤ freq k := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hs : (r*Real.sqrt (freq k))^2 = r^2 * freq k := by
    rw [mul_pow,Real.sq_sqrt hf]
  have hw : r*Real.sqrt (freq k) ≤ 32*Real.exp (r^2/512*freq k) := by
    nlinarith only [Real.add_one_le_exp (r^2/512*freq k),hs,
      sq_nonneg (r*Real.sqrt (freq k)-8)]
  rw [norm_mul,heat_value,Real.exp_neg,← div_eq_mul_inv]
  refine (div_le_div_iff₀ (Real.exp_pos _) hr).mpr ?_
  refine (mul_le_mul_of_nonneg_right (phase k x) hr.le).trans ?_
  linarith only [mul_le_mul_of_nonneg_right hw (norm_nonneg x)]

theorem warm_shift (x : UnitTorus) (u : UnitTorusL2) :
    ‖shift x (smooth hr u)‖ ≤ 128*‖x‖/r*‖u‖ := by
  let T := torusFourierMultiplier (L:=1) _ (by positivity : 0 ≤ 128*‖x‖/r) (mode_bound hr x)
  have he : shift x (smooth hr u) = T u := by
    apply (E).repr.injective
    ext k
    unfold T
    rw [torusFourierMultiplier_repr,shift_coeff,smooth,torusFourierHeat_repr,mul_assoc]
  rw [he]
  exact (T.le_opNorm _).trans
    (mul_le_mul_of_nonneg_right (torusFourierMultiplier_norm_le _ _ _) (norm_nonneg _))

def twice (x : UnitTorus) (u : UnitTorusL2) := -(shift x (shift (-x) u))

theorem twice_eq (x : UnitTorus) (u : UnitTorusL2) :
    twice x u = translate x u + translate (-x) u - (u+u) := by
  simp only [twice,shift,translate,map_sub,neg_neg,← torusTranslationIsometry_symm,
    LinearIsometryEquiv.symm_apply_apply]
  abel

theorem warm_twice (x : UnitTorus) (u : UnitTorusL2) :
    ‖twice x (smooth hr (smooth hr u))‖ ≤ (128*‖x‖/r)^2*‖u‖ := by
  rw [twice,norm_neg,commute hr (-x),sq,mul_assoc]
  refine (warm_shift hr x _).trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
  simpa only [norm_neg] using warm_shift hr (-x) u

end Critical.Tangent.FreeSum.Weight
