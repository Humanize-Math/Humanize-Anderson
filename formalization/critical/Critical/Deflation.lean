import Critical.NodeMeasurable
import Mathlib.Analysis.InnerProductSpace.Positive

/-!
# Removing one maximal eigenvector on physical Haar L²

The residual operator is a compression to the orthogonal complement.
The map on operators and vectors is jointly continuous for the operator
norm. A finite list of discarded vectors can never exhaust an injective
operator on the torus.
-/
noncomputable section
namespace Critical.Modes
open PAM4D FixedMass Readout MeasureTheory
open scoped FixedMass InnerProductSpace ComplexConjugate
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 650000

def dropMode (T : Operator) (v : UnitTorusL2) : Operator :=
  T - (‖T‖:ℂ) • (innerSL ℂ v).smulRight v

theorem dropMode_apply (T : Operator) (v x : UnitTorusL2) :
    dropMode T v x = T x - (‖T‖:ℂ) • (⟪v,x⟫_ℂ • v) := rfl

variable {T R : Operator} {v x : UnitTorusL2}

theorem dropMode_orthogonal (T : Operator) (hx : ⟪v,x⟫_ℂ = 0) : dropMode T v x = T x := by
  rw [dropMode_apply,hx,zero_smul,smul_zero,sub_zero]

theorem dropMode_kill (hu : ‖v‖ = 1) (he : T v = (‖T‖:ℂ) • v) : dropMode T v v = 0 := by
  rw [dropMode_apply,he,inner_self_eq_norm_sq_to_K,hu,RCLike.ofReal_one,one_pow,
    one_smul,sub_self]

theorem dropMode_positive (hp : T.IsPositive) (hu : ‖v‖ = 1)
    (he : T v = (‖T‖:ℂ) • v) : (dropMode T v).IsPositive := by
  let P : Operator := 1 - (innerSL ℂ v).smulRight v
  have hP (x : UnitTorusL2) : P x = x - ⟪v,x⟫_ℂ • v := rfl
  have h₀ (x : UnitTorusL2) : ⟪v,P x⟫_ℂ = 0 := by
    rw [hP,inner_sub_right,inner_smul_right,inner_self_eq_norm_sq_to_K,hu,
      RCLike.ofReal_one,one_pow,mul_one,sub_self]
  have h₁ (x : UnitTorusL2) : ⟪T (P x),v⟫_ℂ = 0 := by
    rw [← inner_conj_symm,← ContinuousLinearMap.adjoint_inner_left,
      hp.isSelfAdjoint.adjoint_eq,he,inner_smul_left,h₀,mul_zero,map_zero]
  have h : dropMode T v = P.adjoint ∘L T ∘L P := by
    apply ContinuousLinearMap.ext
    intro x
    have hd : dropMode T v x = T (P x) := by
      rw [dropMode_apply,hP,map_sub,map_smul,he,smul_comm (‖T‖:ℂ)]
    apply ext_inner_right ℂ
    intro y
    rw [hd,ContinuousLinearMap.comp_apply,ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.adjoint_inner_left,hP y,inner_sub_right,inner_smul_right,
      h₁,mul_zero,sub_zero]
  rw [h]
  exact hp.adjoint_conj P

theorem dropMode_compact (hc : IsCompactOperator T) (v : UnitTorusL2) :
    IsCompactOperator (dropMode T v) := by
  have hid : IsCompactOperator (ContinuousLinearMap.id ℂ ℂ) :=
    (isCompactOperator_iff_image_closedBall_subset_compact _ (by norm_num : (0:ℝ) < 1)).2
      ⟨Metric.closedBall 0 1,isCompact_closedBall _ _,by simp⟩
  have h : IsCompactOperator ((innerSL ℂ v).smulRight v) :=
    (hid.comp_clm (innerSL ℂ v)).clm_comp ((ContinuousLinearMap.id ℂ ℂ).smulRight v)
  exact hc.sub (h.smul (‖T‖:ℂ))

theorem dropMode_continuous :
    Continuous (fun z : Operator × UnitTorusL2 => dropMode z.1 z.2) := by
  have hk : Continuous (fun u : UnitTorusL2 => (innerSL ℂ u).smulRight u) :=
    ((ContinuousLinearMap.smulRightL ℂ UnitTorusL2 UnitTorusL2).continuous.comp
      (innerSL ℂ).continuous).clm_apply continuous_id
  exact continuous_fst.sub ((Complex.continuous_ofReal.comp continuous_fst.norm).smul
    (hk.comp continuous_snd))

set_option maxHeartbeats 2100000 in
set_option synthInstance.maxHeartbeats 120000 in
theorem dropMode_measurable {Ω : Type*} [MeasurableSpace Ω] {T : Ω → Operator}
    {v : Ω → UnitTorusL2} (ht : Measurable T) (hv : Measurable v) :
    Measurable (fun ω => dropMode (T ω) (v ω)) := by
  letI : TopologicalSpace.SeparableSpace UnitTorusL2 := separableSpace_unitTorusL2
  letI : SecondCountableTopologyEither Operator UnitTorusL2 := ⟨Or.inr inferInstance⟩
  exact Continuous.measurable2 (c := dropMode) dropMode_continuous ht hv

/-- If R vanished, the n scalar coordinates against the discarded
vectors would embed L² into ℂⁿ, contradicting the infinite Fourier family. -/
theorem nonzero_of_finite_aux (ht : Function.Injective T) (v : ℕ → UnitTorusL2) (n : ℕ)
    (h : ∀ x : UnitTorusL2, (∀ j < n, ⟪v j,x⟫_ℂ = 0) → R x = T x) : R ≠ 0 := by
  intro hr
  let L : UnitTorusL2 →ₗ[ℂ] Fin n → ℂ :=
    LinearMap.pi (fun i : Fin n => (innerSL ℂ (v i)).toLinearMap)
  have hi : Function.Injective L := by
    intro x y he
    have hxy : ∀ j < n, ⟪v j,x-y⟫_ℂ = 0 := by
      intro j hj
      rw [inner_sub_right, sub_eq_zero]
      exact congrFun he ⟨j,hj⟩
    have hz := h (x-y) hxy
    rw [hr,ContinuousLinearMap.zero_apply,map_sub,eq_comm,sub_eq_zero] at hz
    exact ht hz
  letI : FiniteDimensional ℂ UnitTorusL2 := FiniteDimensional.of_injective L hi
  exact Module.Finite.not_linearIndependent_of_infinite (torusOperatorMode 1)
    (torusOperatorMode_orthonormal 1).linearIndependent

end Critical.Modes
