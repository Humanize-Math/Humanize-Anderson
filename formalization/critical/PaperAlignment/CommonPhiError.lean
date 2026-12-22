import PaperAlignment.CommonPhiOperator

/-! The operator error has Gaussian size against the massless
semigroup. Against the massive semigroup there is also the loss
of the scalar mass factor. -/
noncomputable section
namespace Critical.Shield.Prescribed.Phi
open PAM4D FixedMass MeasureTheory Modes Seed Filter Set Topology
open ProbabilityTheory
open scoped FixedMass NNReal InnerProductSpace ComplexConjugate
local instance commonPhiErrorFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 800000

local notation "X" => Coordinates 4
variable {G : KineticMatrix} {hG : matrixCube G (1/8)} {σ t n : ℝ}


open Stay.Source

def symbol (G : KineticMatrix) (σ : ℝ) (k : Grid 4) :=
  (Real.exp (-σ*(matrixSymbol G k-1)):ℂ)

theorem symbol_le (hG : matrixCube G (1/8)) (hσ : 0 < σ) (k : Grid 4) :
    ‖symbol G σ k‖ ≤ 1 := by
  rw [symbol,Complex.norm_real,Real.norm_of_nonneg (Real.exp_pos _).le,Real.exp_le_one_iff]
  rw [(basis hG).identity,add_sub_cancel_left]
  exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hσ.le)
    (Finset.sum_nonneg fun _ _ => sq_nonneg _)

def heat (hG : matrixCube G (1/8)) (hσ : 0 < σ) : UnitTorusOperator :=
  torusFourierMultiplier _ zero_le_one (symbol_le hG hσ)

theorem tail_norm (hG : matrixCube G (1/8)) (ht : 0 < t) (hu : t ≤ 1) (hn : 0 < n) :
    ‖heat hG (heatTime ht hn) - operator hG ht hn‖ ≤ loss n := by
  let d := fun k => symbol G (t/n^2) k - coefficient hG ht hn k
  have hd : ∀ k, ‖d k‖ ≤ loss n := mode_error hG ht hu hn
  have hp : 0 ≤ loss n := by unfold loss;positivity
  have he : heat hG (heatTime ht hn) - operator hG ht hn =
      torusFourierMultiplier d hp hd := by
    apply ContinuousLinearMap.ext
    intro f
    apply (torusOperatorFourierBasis 1).repr.injective
    ext k
    rw [ContinuousLinearMap.sub_apply,map_sub,lp.coeFn_sub,Pi.sub_apply,operator,heat,
      torusFourierMultiplier_repr,torusFourierMultiplier_repr,torusFourierMultiplier_repr]
    exact (sub_mul _ _ _).symm
  rw [he]
  exact torusFourierMultiplier_norm_le _ _ _

theorem massive_norm (hG : matrixCube G (1/8)) (ht : 0 < t) (hu : t ≤ 1) (hn : 0 < n) :
    ‖heatAt G hG (t/n^2) - operator hG ht hn‖ ≤ t/n^2 + loss n := by
  let σ := t/n^2
  have hs : 0 < σ := heatTime ht hn
  let T := heat hG hs
  have hd : heatAt G hG σ = (Real.exp (-σ):ℂ) • T := by
    apply ContinuousLinearMap.ext
    intro f
    apply (torusOperatorFourierBasis 1).repr.injective
    ext k
    rw [ContinuousLinearMap.smul_apply,map_smul,lp.coeFn_smul,Pi.smul_apply,smul_eq_mul,
      heatAt,torusFourierMultiplier_repr,max_eq_right hs.le]
    unfold T
    rw [heat,torusFourierMultiplier_repr,symbol,← mul_assoc,← Complex.ofReal_mul,
      ← Real.exp_add,freeHeatSymbol,show -σ + -σ*(matrixSymbol G k - 1) = -σ*matrixSymbol G k by ring]
  refine (norm_sub_le_norm_sub_add_norm_sub _ T _).trans (add_le_add ?_ (tail_norm hG ht hu hn))
  change ‖heatAt G hG σ - T‖ ≤ σ
  rw [hd,norm_sub_rev,show T - (Real.exp (-σ):ℂ) • T =
    ((1-Real.exp (-σ):ℝ):ℂ) • T by rw [Complex.ofReal_sub,Complex.ofReal_one,sub_smul,one_smul]]
  refine (norm_smul_le ((1-Real.exp (-σ):ℝ):ℂ) T).trans ?_
  have h₀ := sub_nonneg.mpr (Real.exp_le_one_iff.mpr (neg_nonpos.mpr hs.le))
  rw [Complex.norm_real,Real.norm_of_nonneg h₀]
  exact (mul_le_of_le_one_right h₀ (show ‖T‖ ≤ 1 from torusFourierMultiplier_norm_le _ _ _)).trans
    (by linarith only [Real.add_one_le_exp (-σ)])

#print axioms tail_norm
#print axioms massive_norm
end Critical.Shield.Prescribed.Phi
