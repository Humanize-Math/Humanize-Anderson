import PaperAlignment.WaveAverageFourier

/-! Exact Haar-averaged orthogonality at two displaced endpoints. -/
noncomputable section
namespace Critical.Waves
namespace Kernel
open PAM4D FixedMass MeasureTheory Filter Stay.Source.EndpointKernel
open scoped FixedMass ComplexConjugate InnerProductSpace
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 960000

variable {n : ℕ}

theorem mode_pair (p q : Grid 4) (x y : UnitTorus) :
    (∫ z, mode p (x+z) * mode q (y+z)) =
      mode p x * mode q y * (if p+q=0 then 1 else 0) := by
  have he (z : UnitTorus) : mode p (x+z)*mode q (y+z) =
      (mode p x * mode q y) * torusOperatorModeFn 1 (p+q) z := by
    unfold mode
    rw [torusOperatorModeFn_unit_add,torusOperatorModeFn_unit_add,
      torusOperatorModeFn_unit_frequency_add]
    ring
  simp_rw [he,integral_const_mul,integral_torusOperatorModeFn_unit]

theorem test_as_modes (p : Grid 4) (x : UnitTorus) :
    test p x = ((Real.sqrt 2)⁻¹:ℂ) * (mode p x + mode (-p) x) := by
  unfold test mode
  rw [torusOperatorModeFn_unit_neg]

theorem test_mean (k : WaveIndex n) (x : UnitTorus) :
    (∫ z, test (momentum k) (x+z)) = 0 := by
  have h : momentum k ≠ 0 := by
    intro he
    have := momentum_positive k 0
    rw [he,Pi.zero_apply] at this
    exact (lt_irrefl _) this
  rw [integral_add_left_eq_self]
  simp_rw [test_as_modes,integral_const_mul]
  rw [integral_add ((mode_cont _).integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)) ((mode_cont _).integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _))]
  simp [mode,integral_torusOperatorModeFn_unit,h]

theorem test_terms (p q : Grid 4) (x y : UnitTorus) :
    (∫ z, test p (x+z) * test q (y+z)) =
      (1/2:ℂ) * (mode p x * mode q y * (if p+q=0 then 1 else 0)
          + mode p x * mode (-q) y * (if p + -q=0 then 1 else 0)
          + (mode (-p) x * mode q y * (if -p+q=0 then 1 else 0)
          + mode (-p) x * mode (-q) y * (if -p + -q=0 then 1 else 0))) := by
  have hh (p q : Grid 4) : Integrable (fun z => mode p (x+z) * mode q (y+z)) :=
    (((mode_cont p).comp (continuous_const.add continuous_id)).mul
      ((mode_cont q).comp (continuous_const.add continuous_id))).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have he (z : UnitTorus) : test p (x+z) * test q (y+z) =
      (1/2:ℂ) * (mode p (x+z)*mode q (y+z)+mode p (x+z)*mode (-q) (y+z) +
      (mode (-p) (x+z)*mode q (y+z)+mode (-p) (x+z)*mode (-q) (y+z))) := by
    rw [test_as_modes,test_as_modes,mul_mul_mul_comm,
      ← sq, inv_pow,← Complex.ofReal_pow,Real.sq_sqrt (by norm_num)]
    push_cast
    ring
  simp_rw [he,integral_const_mul]
  erw [integral_add ((hh p q).add (hh p (-q))) ((hh (-p) q).add (hh (-p) (-q))),
     integral_add (hh _ _) (hh _ _),integral_add (hh _ _) (hh _ _)]
  simp_rw [mode_pair]

end Kernel
end Critical.Waves
end
