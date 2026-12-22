import Critical.DecayWeight

/-! Additive accounting of the effect of exponential conjugation.
A multiplication potential contributes exactly zero, regardless of
the size of the microscopic clipping threshold. -/
noncomputable section
namespace Critical.Decay
open FixedMass PAM4D MeasureTheory
open scoped FixedMass ComplexConjugate InnerProductSpace ContDiff ContinuousMap
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 480000

def Cost (T : UnitTorusOperator) (ψ : C(UnitTorus, ℝ)) (d : ℝ) : Prop :=
  ∀ u : UnitTorusL2, -(⟪u,kernelDoubleCommutator T (weight ψ) u⟫_ℂ).re/2 ≤
    d*‖weight ψ u‖^2

variable {ψ : C(UnitTorus, ℝ)} {T V : UnitTorusOperator} {c d : ℝ}

theorem weight_sym (u v : UnitTorusL2) :
    ⟪u,weight ψ v⟫_ℂ = ⟪weight ψ u,v⟫_ℂ :=
  torusMultiplication_symmetric _ (fun _ => Complex.conj_ofReal _) u v

theorem Cost.mono (h : Cost T ψ c) (hle : c ≤ d) : Cost T ψ d :=
  fun u => (h u).trans (mul_le_mul_of_nonneg_right hle (sq_nonneg _))

theorem Cost.zero (ψ : C(UnitTorus,ℝ)) : Cost 0 ψ 0 := by
  intro u
  simp [kernelDoubleCommutator]

theorem Cost.locality (h : ∀ u, T (weight ψ u) = weight ψ (T u)) :
    Cost T ψ 0 := by
  intro u
  rw [kernelDoubleCommutator,h,h,show weight ψ (weight ψ (T u)) -
      (weight ψ (weight ψ (T u)) + weight ψ (weight ψ (T u))) +
      weight ψ (weight ψ (T u)) = 0 by abel]
  simp

theorem Cost.add (h : Cost T ψ c) (g : Cost V ψ d) : Cost (T+V) ψ (c+d) := by
  intro u
  have he : kernelDoubleCommutator (T+V) (weight ψ) u =
      kernelDoubleCommutator T (weight ψ) u + kernelDoubleCommutator V (weight ψ) u := by
    simp only [kernelDoubleCommutator,ContinuousLinearMap.add_apply,map_add]
    abel
  rw [he,inner_add_right,Complex.add_re,add_mul]
  linarith only [h u,g u]

theorem Cost.scale (h : Cost T ψ c) (hd : 0 ≤ d) : Cost ((d:ℂ) • T) ψ (d*c) := by
  intro u
  have he : kernelDoubleCommutator ((d:ℂ) • T) (weight ψ) u =
      (d:ℂ) • kernelDoubleCommutator T (weight ψ) u := by
    simp only [kernelDoubleCommutator,ContinuousLinearMap.smul_apply,map_smul,smul_add,smul_sub]
  rw [he,inner_smul_right,Complex.re_ofReal_mul]
  linarith only [mul_le_mul_of_nonneg_left (h u) hd]

theorem Cost.error (h : Cost T ψ c)
    (ht : ∀ u v, ⟪T u,v⟫_ℂ = ⟪u,T v⟫_ℂ) (u : UnitTorusL2) :
    (⟪T (weight ψ u),weight ψ u⟫_ℂ).re - (⟪weight ψ (T u),weight ψ u⟫_ℂ).re ≤
      c * ‖weight ψ u‖^2 := by
  have he := h u
  simp only [kernelDoubleCommutator,inner_add_right,inner_sub_right,Complex.add_re,
    Complex.sub_re,weight_sym] at he
  have hr : (⟪weight ψ (weight ψ u),T u⟫_ℂ).re = (⟪weight ψ (T u),weight ψ u⟫_ℂ).re := by
    rw [← inner_conj_symm,Complex.conj_re,weight_sym]
  rw [← ht u,weight_sym (T u),hr,← ht (weight ψ u)] at he
  linarith only [he]

theorem Error.add {A B : UnitTorusDomain →ₗ[ℂ] UnitTorusL2}
    (h : Error A ψ c) (g : Cost T ψ d) (ht : ∀ u v, ⟪T u,v⟫_ℂ = ⟪u,T v⟫_ℂ)
    (eq : ∀ u, B u = A u + T (u:UnitTorusL2)) : Error B ψ (c+d) := by
  intro u v hv
  have he := g.error ht (u:UnitTorusL2)
  rw [← hv] at he
  rw [eq,eq,map_add,inner_add_left,inner_add_left,Complex.add_re,Complex.add_re,add_mul]
  linarith only [he,h u v hv]

end Critical.Decay

