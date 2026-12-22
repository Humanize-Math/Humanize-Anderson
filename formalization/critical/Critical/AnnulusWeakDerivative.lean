import Critical.AnnulusWeakDense

noncomputable section
namespace Critical.Tangent.Cylindrical
open PAM4D FixedMass Critical.Readout TopologicalSpace Set Filter Topology MeasureTheory
open scoped NNReal FixedMass InnerProductSpace ComplexConjugate
local instance annularDerivativeFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 230000



variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {V : E → Operator} {C : ℝ≥0} {z : E}



def coeff (V : E → Operator) (x y : UnitTorusL2) (z : E) := ⟪V z x,y⟫_ℂ

omit [NormedSpace ℝ E] in
theorem coeff_lip (h : LipschitzWith C V) (x y : UnitTorusL2) :
    LipschitzWith (C * ‖x‖₊ * ‖y‖₊) (coeff V x y) := by
  refine LipschitzWith.of_dist_le_mul fun a b => ?_
  rw [coeff,coeff,dist_eq_norm,← inner_sub_left,← ContinuousLinearMap.sub_apply,
    NNReal.coe_mul,NNReal.coe_mul,coe_nnnorm,coe_nnnorm]
  refine (norm_inner_le_norm _ _).trans ((mul_le_mul_of_nonneg_right
    (((V a - V b).le_opNorm x).trans (mul_le_mul_of_nonneg_right
      (h.norm_sub_le a b) (norm_nonneg _))) (norm_nonneg _)).trans_eq ?_)
  rw [dist_eq_norm]
  ring

def Derivative (V : E → Operator) (z : E) (D : E →L[ℝ] Operator) : Prop :=
  ∀ u, weak (fun t => trial V z t u) (𝓝[≠] (0:ℝ)) (D u)

theorem coefficient_slope (V : E → Operator) (x y : UnitTorusL2) (u z : E) (t : ℝ) :
    ⟪trial V z t u x,y⟫_ℂ = trial (coeff V x y) z t u := by
  rw [trial,trial,ContinuousLinearMap.smul_apply,ContinuousLinearMap.sub_apply,
    ← Complex.coe_smul,inner_smul_left,Complex.conj_ofReal,← Complex.real_smul,inner_sub_left]
  rfl

theorem derivative_of_matrix (h : LipschitzWith C V) {S : Set UnitTorusL2} (hs : Dense S)
    (ht : ∀ x ∈ S, ∀ y ∈ S, LinearAt (coeff V x y) z) :
    ∃ D, ‖D‖ ≤ C ∧ Derivative V z D := by
  have hw (u : E) : ∃ U, ‖U‖ ≤ C * ‖u‖ ∧ weak (fun t => trial V z t u) (𝓝[≠] (0:ℝ)) U := by
    refine weak_dense ?_ hs ?_
    · filter_upwards [self_mem_nhdsWithin] with t he
      simpa only [trial,zero_smul,add_zero,sub_self,smul_zero,dist_zero_right] using
        trial_lip h z (show t ≠ 0 from he) u 0
    intro x hx y hy
    refine ⟨_,((ht x hx y hy).1 u).tendsto_slope_zero.congr' (.of_forall fun t => ?_)⟩
    exact (coefficient_slope V x y u z t).symm
  choose D hb hd using hw
  have he (x) (hx : x ∈ S) (y) (hy : y ∈ S) (u) :
      ⟪D u x,y⟫_ℂ = lineDeriv ℝ (coeff V x y) z u := by
    apply tendsto_nhds_unique (hd u x y)
    exact ((ht x hx y hy).1 u).tendsto_slope_zero.congr'
      (.of_forall fun t => (coefficient_slope V x y u z t).symm)
  let A : E →ₗ[ℝ] Operator := {
    toFun := D
    map_add' := by
      intro a b
      refine dense_ext hs fun x hx y hy => ?_
      rw [ContinuousLinearMap.add_apply,inner_add_left,he x hx y hy,he x hx y hy,he x hx y hy]
      exact (ht x hx y hy).2 a b
    map_smul' := by
      intro a b
      refine dense_ext hs fun x hx y hy => ?_
      rw [ContinuousLinearMap.smul_apply,RingHom.id_apply,← Complex.coe_smul a (D b x),inner_smul_left,Complex.conj_ofReal,← Complex.real_smul,
        he x hx y hy,he x hx y hy,lineDeriv_smul] }
  exact ⟨A.mkContinuous C hb,LinearMap.mkContinuous_norm_le _ C.property _,hd⟩

end Critical.Tangent.Cylindrical
