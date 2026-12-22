import Critical.BornExpansion

/-! Diagonal matrix element of the cubic polynomial. The two
scalar cross terms use the same Green eigenvalue. -/
noncomputable section
namespace Critical.Trajectory.FirstContact
open PAM4D FixedMass MeasureTheory Modes Readout RealAxis RealAxis.HeatSymbol
open scoped FixedMass InnerProductSpace ComplexConjugate
local instance polynomialValueFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 320000

namespace Born

variable (Y K : UnitTorusOperator) (f : UnitTorusL2)

theorem polynomial_pair (g c κ : ℝ)
    (hy : ∀ u v, ⟪u,Y v⟫_ℂ = ⟪Y u,v⟫_ℂ)
    (hk : ∀ u v, ⟪u,K v⟫_ℂ = ⟪K u,v⟫_ℂ)
    (hf : K f = (κ:ℂ) • f) (hn : ‖f‖ = 1) :
    ⟪f,polynomial K ((g:ℂ) • Y) ((c:ℂ) • 1) f⟫_ℂ =
      (g:ℂ)*⟪f,Y f⟫_ℂ - c + (g^2:ℝ)*⟪f,Y (K (Y f))⟫_ℂ -
      (2*g*c*κ:ℝ)*⟪f,Y f⟫_ℂ + (g*g^2:ℝ)*⟪K (Y f),Y (K (Y f))⟫_ℂ := by
  have he : ⟪f,K (Y f)⟫_ℂ = (κ:ℂ)*⟪f,Y f⟫_ℂ := by
    rw [hk,hf,inner_smul_left,Complex.conj_ofReal]
  have hc : ⟪f,Y (K (Y (K (Y f))))⟫_ℂ = ⟪K (Y f),Y (K (Y f))⟫_ℂ := by
    rw [hy f,hk]
  have hh : ⟪f,f⟫_ℂ = 1 := by rw [inner_self_eq_norm_sq_to_K,hn];simp
  simp only [polynomial,ContinuousLinearMap.add_apply,ContinuousLinearMap.sub_apply,
    ContinuousLinearMap.smul_apply,ContinuousLinearMap.one_apply,ContinuousLinearMap.mul_apply,
    map_smul,hf,inner_add_right,inner_sub_right,inner_smul_right,he,hc,hh]
  push_cast
  ring

end Born
end Critical.Trajectory.FirstContact
