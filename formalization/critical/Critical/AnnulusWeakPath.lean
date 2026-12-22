import Critical.AnnulusWeakSandwich

noncomputable section
namespace Critical.Tangent.Cylindrical
open PAM4D FixedMass Critical.Readout TopologicalSpace Set Filter Topology MeasureTheory
open scoped NNReal FixedMass InnerProductSpace ComplexConjugate
local instance annularWeakPathFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 230000



variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {V : E → Operator} {C : ℝ≥0} {z : E}


open Shield.Method.Vary.Lens.Annular


theorem moving_sandwich {ι : Type*} {l : Filter ι} {K : ℝ} {D R : Operator}
    {T U : ι → Operator} (hc : IsCompactOperator R)
    (hs : ∀ x y, ⟪R x,y⟫_ℂ = ⟪x,R y⟫_ℂ) (hk : 0 ≤ K) (hb : ∀ᶠ i in l, ‖T i‖ ≤ K)
    (h : weak T l D) (hu : Tendsto U l (𝓝 R)) :
    Tendsto (fun i => U i * T i * R) l (𝓝 (R * D * R)) := by
  have ht : Tendsto (fun i => (U i-R)*T i*R) l (𝓝 0) := by
    refine tendsto_zero_iff_norm_tendsto_zero.mpr ?_
    have hl := (((hu.sub (tendsto_const_nhds (x:=R))).norm.mul_const K).mul_const ‖R‖)
    rw [sub_self,norm_zero,zero_mul,zero_mul] at hl
    refine squeeze_zero' (.of_forall fun _ => norm_nonneg _) ?_ hl
    filter_upwards [hb] with i hi
    exact (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right
      ((norm_mul_le _ _).trans (mul_le_mul_of_nonneg_left hi (norm_nonneg _))) (norm_nonneg _))
  simpa only [sub_mul,sub_add_cancel,zero_add] using ht.add (compact_sandwich hc hs hk hb h)

def velocity (V : E → Operator) (f : ℝ → E) (t r : ℝ) :=
  r⁻¹ • (V (f (t+r)) - V (f t))

variable {f : ℝ → E} {t : ℝ} {u : E}
omit [NormedSpace ℝ E] in
theorem velocity_bound {L : ℝ≥0} (hv : LipschitzWith C V) (hf : LipschitzWith L f) :
    ∀ᶠ r in 𝓝[≠] (0:ℝ), ‖velocity V f t r‖ ≤ C * (L:ℝ) := by
  filter_upwards [self_mem_nhdsWithin] with r hr
  rw [velocity,norm_smul r⁻¹ (V (f (t+r))-V (f t)),norm_inv,inv_mul_le_iff₀ (norm_pos_iff.mpr hr)]
  simpa only [Function.comp_def,add_sub_cancel_left,add_sub_cancel_right,
    NNReal.coe_mul,mul_comm ‖r‖] using (hv.comp hf).norm_sub_le (t+r) t

theorem velocity_weak (hv : LipschitzWith C V) (hf : HasDerivAt f u t)
    {D : E →L[ℝ] Operator} (hd : Derivative V (f t) D) :
    weak (velocity V f t) (𝓝[≠] (0:ℝ)) (D u) := by
  have hu := hasDerivAt_iff_tendsto_slope_zero.mp hf
  have ht : Tendsto (fun r => velocity V f t r - trial V (f t) r u) (𝓝[≠] 0) (𝓝 0) := by
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    have hh := (hu.dist (tendsto_const_nhds (x:=u))).const_mul (C:ℝ)
    rw [dist_self,mul_zero] at hh
    refine squeeze_zero' (.of_forall fun _ => norm_nonneg _) ?_ hh
    filter_upwards [self_mem_nhdsWithin] with r hr
    have hx := trial_lip hv (f t) (show r ≠ 0 from hr) (r⁻¹ • (f (t+r)-f t)) u
    rw [dist_eq_norm,trial,smul_inv_smul₀ (show r ≠ 0 from hr),add_sub_cancel] at hx
    exact hx
  intro x y
  have hc : Continuous (fun A : Operator => ⟪A x,y⟫_ℂ) :=
    (continuous_id.clm_apply continuous_const).inner continuous_const
  have hm := (((hc.tendsto 0).comp ht).add (hd u x y))
  simpa only [Function.comp_def,ContinuousLinearMap.sub_apply,inner_sub_left,sub_add_cancel,
    ContinuousLinearMap.zero_apply,inner_zero_left,zero_add] using hm

end Critical.Tangent.Cylindrical
