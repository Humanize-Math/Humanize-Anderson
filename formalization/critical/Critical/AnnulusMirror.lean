import Critical.AnnulusPullback

/-! Reflecting the observed tape and averaging retains precisely the local noise components. -/
noncomputable section
namespace Critical.Tangent.Cylindrical
open PAM4D FixedMass TopologicalSpace Set Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal InnerProductSpace
set_option maxHeartbeats 230000

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E]
    {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
    {Ξ : Type} [MeasurableSpace Ξ] {ξ : Measure Ξ} {W : WhiteNoiseLaw ξ P}
    {X : Ω → E} {J : Lp ℝ 2 ξ →L[ℝ] E}


variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  {B : Type} [NormedAddCommGroup B] [NormedSpace ℝ B] [MeasurableSpace B]


variable [CompleteSpace H] {d : Gauss P H} {I : H →L[ℝ] B} {a : H}
  {T : Ω → B} {k : Lp ℝ 2 ξ →ₗᵢ[ℝ] H}


def reflectLocal (k : Lp ℝ 2 ξ →ₗᵢ[ℝ] H) : H →ₗᵢ[ℝ] H where
  toFun x := (2:ℝ) • k (k.toContinuousLinearMap.adjoint x) - x
  map_add' x y := by simp only [map_add,smul_add]; abel
  map_smul' t x := by simp only [map_smul,RingHom.id_apply,smul_sub,smul_comm (2:ℝ) t]
  norm_map' x := by
    change ‖(2:ℝ) • k (k.toContinuousLinearMap.adjoint x) - x‖ = ‖x‖
    have hh := ContinuousLinearMap.adjoint_inner_right k.toContinuousLinearMap
      (k.toContinuousLinearMap.adjoint x) x
    change ⟪k.toContinuousLinearMap.adjoint x,k.toContinuousLinearMap.adjoint x⟫_ℝ =
      ⟪k (k.toContinuousLinearMap.adjoint x),x⟫_ℝ at hh
    rw [real_inner_self_eq_norm_sq] at hh
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    rw [norm_sub_sq_real,real_inner_smul_left,← hh,norm_smul,k.norm_map,Real.norm_of_nonneg
      (by norm_num : (0:ℝ) ≤ 2)]
    ring

namespace Gauss.Test

variable [BorelSpace B] [SecondCountableTopology B] [CompleteSpace B] [IsProbabilityMeasure P]

omit [BorelSpace B] [MeasurableSpace B] [SecondCountableTopology B] [CompleteSpace B]
  [IsProbabilityMeasure P] in
theorem adjoint_probe (k : Lp ℝ 2 ξ →ₗᵢ[ℝ] H) (I : H →L[ℝ] B) (ℓ : B →L[ℝ] ℝ) :
    probe (I.comp k.toContinuousLinearMap) ℓ = k.toContinuousLinearMap.adjoint (probe I ℓ) := by
  apply ext_inner_left ℝ
  intro v
  rw [probe_eval,ContinuousLinearMap.adjoint_inner_right,probe_eval,ContinuousLinearMap.comp_apply]

theorem localize (h : d.Test T I) (hi : MemLp T 2 P) (k : Lp ℝ 2 ξ →ₗᵢ[ℝ] H) :
    ∃ V : Ω → B, MemLp V 2 P ∧ d.Test V
      ((I.comp k.toContinuousLinearMap).comp k.toContinuousLinearMap.adjoint) := by
  obtain ⟨U,hu,hq,hl⟩ := h.orbit (reflectLocal k)
  have hi' : MemLp U 2 P := by
    refine (memLp_two_iff_integrable_sq_norm hu.aestronglyMeasurable).mpr ?_
    have he : MeasurePreserving T P (P.map T) := ⟨h.measured,rfl⟩
    have hf : MeasurePreserving U P (P.map T) := ⟨hu,hq⟩
    have hh : AEStronglyMeasurable (fun x : B => ‖x‖^2) (P.map T) :=
      (measurable_id.norm.pow_const 2).aestronglyMeasurable
    exact (hf.integrable_comp hh).mpr ((he.integrable_comp hh).mp
      ((memLp_two_iff_integrable_sq_norm hi.aestronglyMeasurable).mp hi))
  refine ⟨(fun z => (1/2:ℝ) • (U z + T z)), (hi'.add hi).const_smul (1/2:ℝ),
    measurable_const.smul (hu.add h.measured),fun ℓ => ?_⟩
  let v := k (k.toContinuousLinearMap.adjoint (probe I ℓ))
  have hs : (reflectLocal k) (probe I ℓ) + probe I ℓ = (2:ℝ) • v := sub_add_cancel _ _
  filter_upwards [h.linear ℓ,hl ℓ,d.linear ((reflectLocal k) (probe I ℓ)) (probe I ℓ),
     d.scalar 2 v] with z ht hx hc hm
  rw [hs,hm,hx,ht] at hc
  rw [Projection.local_probe,adjoint_probe,map_smul,map_add,smul_eq_mul,← hc]
  change d.read v z = _
  ring

end Gauss.Test
end Critical.Tangent.Cylindrical

