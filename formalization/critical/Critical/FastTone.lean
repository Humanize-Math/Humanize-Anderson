import Critical.FastEntry
import Mathlib.Analysis.Calculus.SmoothSeries

noncomputable section
namespace Critical.LinearFlow.Meter
open Set MeasureTheory Filter Topology PAM4D FixedMass Readout
open scoped FixedMass InnerProductSpace ComplexConjugate
set_option maxHeartbeats 320000

local notation "Op" => UnitTorusOperator
local notation "E₀" => UnitTorusL2

local instance fastToneOne : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
local notation "I" => Grid 4

def tone (k : I) : Op :=
  (innerSL ℂ (torusOperatorMode 1 k)).smulRight (torusOperatorMode 1 k)

theorem tone_norm (k : I) : ‖tone k‖ ≤ 1 := by
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun f => ?_
  rw [tone,ContinuousLinearMap.smulRight_apply,norm_smul,
    (torusOperatorMode_orthonormal 1).norm_eq_one,mul_one]
  simpa only [(torusOperatorMode_orthonormal 1).norm_eq_one] using
    norm_inner_le_norm (𝕜 := ℂ) (torusOperatorMode 1 k) f

def harmonics (f : I → ℝ) : Op := ∑' k, f k • tone k

theorem harmonics_sum {f : I → ℝ} (h : Summable f) : Summable (fun k => f k • tone k) :=
  Summable.of_norm_bounded _ h.norm fun k =>
    (norm_smul_le _ _).trans (mul_le_of_le_one_right (norm_nonneg _) (tone_norm k))

theorem harmonics_repr {f : I → ℝ} (h : Summable f) (u : E₀) (k : I) :
    (torusOperatorFourierBasis 1).repr (harmonics f u) k =
      (f k : ℂ) * (torusOperatorFourierBasis 1).repr u k := by
  rw [HilbertBasis.repr_apply_apply,HilbertBasis.repr_apply_apply,
    torusOperatorFourierBasis_apply]
  have hs := (((harmonics_sum h).hasSum.mapL (ContinuousLinearMap.apply ℂ E₀ u)).mapL
    (innerSL ℂ (torusOperatorMode 1 k))).tsum_eq
  refine hs.symm.trans ?_
  simp only [Function.comp_apply,ContinuousLinearMap.apply_apply,innerSL_apply,
    ContinuousLinearMap.smul_apply,← Complex.coe_smul,tone,ContinuousLinearMap.smulRight_apply,
    inner_smul_right,orthonormal_iff_ite.mp (torusOperatorMode_orthonormal 1),mul_ite,
    mul_one,mul_zero]
  rw [tsum_eq_single k (fun j hj => if_neg (Ne.symm hj)),if_pos rfl]

theorem harmonics_mode {f : I → ℝ} (h : Summable f) (k : I) :
    harmonics f (torusOperatorMode 1 k) = (f k:ℂ) • torusOperatorMode 1 k := by
  apply (torusOperatorFourierBasis 1).repr.injective
  ext j
  rw [harmonics_repr h,map_smul,lp.coeFn_smul,Pi.smul_apply,smul_eq_mul]
  by_cases hj : j = k
  · rw [hj]
  rw [HilbertBasis.repr_apply_apply,torusOperatorFourierBasis_apply,
    (torusOperatorMode_orthonormal 1).inner_eq_zero hj,mul_zero,mul_zero]

theorem harmonics_symm {f : I → ℝ} (h : Summable f) : Symmetric (harmonics f) := by
  intro u v
  let e := (torusOperatorFourierBasis 1).repr
  rw [← e.inner_map_map (harmonics f u),← e.inner_map_map u,lp.inner_eq_tsum,lp.inner_eq_tsum]
  refine tsum_congr fun k => ?_
  change ⟪e (harmonics f u) k,e v k⟫_ℂ = ⟪e u k,e (harmonics f v) k⟫_ℂ
  simp only [e,harmonics_repr h,← smul_eq_mul,inner_smul_right,inner_smul_left,Complex.conj_ofReal]

theorem harmonics_deriv {f g : ℝ → I → ℝ} {M : I → ℝ} {t : ℝ}
    (ht : t ∈ Ioo (0:ℝ) 1) (hm : Summable M) (hs : Summable (f t))
    (h : ∀ s ∈ Ioo (0:ℝ) 1, ∀ k, HasDerivAt (fun u => f u k) (g s k) s)
    (hb : ∀ s ∈ Ioo (0:ℝ) 1, ∀ k, |g s k| ≤ M k) :
    HasDerivAt (fun u => harmonics (f u)) (harmonics (g t)) t := by
  refine hasDerivAt_tsum_of_isPreconnected (g := fun k s => f s k • tone k)
    (g' := fun k s => g s k • tone k) hm isOpen_Ioo isPreconnected_Ioo
    (fun k s hu => (h s hu k).smul_const (tone k)) ?_ ht (harmonics_sum hs) ht
  intro k s hu
  change ‖g s k • tone k‖ ≤ M k
  refine (norm_smul_le (g s k) (tone k)).trans ?_
  rw [Real.norm_eq_abs]
  exact (mul_le_of_le_one_right (abs_nonneg _) (tone_norm _)).trans (hb s hu k)

end Critical.LinearFlow.Meter

