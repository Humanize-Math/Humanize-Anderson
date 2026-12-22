import PaperAlignment.WaveAverageTensor
import PaperAlignment.WaveTheta
import FixedMass.PhysicalTerminalFourierDiagonal
import FixedMass.PhysicalModeLipschitz

/-! The positive box of harmonic indices has neither repetitions nor
opposite frequencies. -/
noncomputable section
namespace Critical.Waves
namespace Kernel
open PAM4D FixedMass MeasureTheory Filter Stay.Source.EndpointKernel
open scoped FixedMass ComplexConjugate InnerProductSpace
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 960000

variable {n : ℕ}

theorem momentum_positive (k : WaveIndex n) (i : Fin 4) : 0 < momentum k i := by
  change 0 < ((k i).val:ℤ)+1
  omega

theorem momentum_unique {k l : WaveIndex n} (h : momentum k = momentum l) : k=l := by
  funext i
  have he := congrFun h i
  apply Fin.ext
  unfold momentum at he
  omega

theorem momentum_opposite (k l : WaveIndex n) : momentum k ≠ - momentum l := by
  intro h
  have he := congrFun h 0
  rw [Pi.neg_apply] at he
  linarith only [he,momentum_positive k 0,momentum_positive l 0]

theorem momentum_width (k : WaveIndex n) :
    (torusOperatorModeLipschitzConstant (momentum k) : ℝ) ≤ 8*Real.pi*(n:ℝ) := by
  change (∑ i, 2 * Real.pi * |(momentum k i:ℝ)|) ≤ _
  refine (Finset.sum_le_sum (g:=fun _ => 2 * Real.pi * (n:ℝ)) fun i _ => ?_).trans_eq ?_
  · apply mul_le_mul_of_nonneg_left _ (by positivity)
    rw [abs_of_pos (by exact_mod_cast momentum_positive k i : 0 < (momentum k i:ℝ))]
    change (((k i).val + 1:ℤ):ℝ) ≤ (n:ℝ)
    exact_mod_cast (k i).isLt
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_ofNat]
  ring

def mode (p : Grid 4) (x : UnitTorus) := torusOperatorModeFn 1 p x
def test (p : Grid 4) (x : UnitTorus) :=
  ((Real.sqrt 2)⁻¹:ℂ) * (mode p x + conj (mode p x))

theorem mode_norm (p : Grid 4) (x : UnitTorus) : ‖mode p x‖ = 1 :=
  norm_unitTorusOperatorModeFn _ _

theorem mode_cont (p : Grid 4) : Continuous (mode p) :=
  continuous_unitTorusOperatorModeFn p

theorem test_cont (p : Grid 4) : Continuous (test p) :=
  continuous_const.mul ((mode_cont p).add (Complex.continuous_conj.comp (mode_cont p)))

theorem test_real (p : Grid 4) (x : UnitTorus) : conj (test p x) = test p x := by
  simp only [test,map_mul,map_add,map_inv₀,Complex.conj_ofReal,starRingEnd_self_apply]
  rw [add_comm]

theorem test_norm (p : Grid 4) (x : UnitTorus) : ‖test p x‖ ≤ 2 := by
  rw [test,norm_mul,norm_inv,Complex.norm_real,Real.norm_of_nonneg (Real.sqrt_nonneg _)]
  have he := norm_add_le (mode p x) (conj (mode p x))
  rw [Complex.norm_conj,mode_norm] at he
  refine (mul_le_of_le_one_left (norm_nonneg _) ?_).trans (he.trans (by norm_num))
  exact inv_le_one_of_one_le₀ (Real.le_sqrt_of_sq_le (by norm_num))

end Kernel
end Critical.Waves
end
