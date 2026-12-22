import Critical.AnnulusShell

/-! A lossless, square integrable record of an unsmoothed Gaussian channel. -/
noncomputable section
namespace Critical.Tangent.Cylindrical
open PAM4D FixedMass TopologicalSpace Set Filter Topology MeasureTheory ProbabilityTheory
open scoped ScoreNoise NNReal FixedMass InnerProductSpace ContinuousMap
local instance annularAtlasFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 260000
set_option synthInstance.maxHeartbeats 120000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
  {n : ℕ}
local notation "ν₀" => (Seed.product P : Measure (ℕ → Ω))


namespace Raw
open ContinuousLinearMap

def basis : HilbertBasis ℕ ℝ RealTorusL2 := Classical.choice Local.real_basis

def axis (i : ℕ) := ((1/2:ℝ)^i) • basis i

def entry (i : ℕ) : RealTorusL2 →L[ℝ] ℝ := innerSL ℝ (basis i)

theorem code : MeasurableEmbedding (fun x i => entry i x) := by
  have hc : Continuous (fun x i => entry i x) := continuous_pi fun i => (entry i).continuous
  refine hc.measurableEmbedding ?_
  intro u v huv
  apply basis.repr.injective
  ext i
  rw [HilbertBasis.repr_apply_apply,HilbertBasis.repr_apply_apply]
  exact congrFun huv i

theorem norm_axis (i : ℕ) : ‖axis i‖ = (1/2:ℝ)^i := by
  rw [axis,norm_smul,basis.orthonormal.norm_eq_one,mul_one,Real.norm_of_nonneg (by positivity)]

def component (i : ℕ) : RealTorusL2 →L[ℝ] RealTorusL2 :=
  (innerSL ℝ (axis i)).smulRight (basis i)

theorem summable_components : Summable component := by
  refine Summable.of_norm_bounded (fun i : ℕ => (1/2:ℝ)^i)
    (summable_geometric_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)) ?_
  intro i
  rw [component,norm_smulRight_apply,innerSL_apply_norm,basis.orthonormal.norm_eq_one,
    mul_one,norm_axis]

def lift := ∑' i, component i

theorem entry_component (x : RealTorusL2) (i j : ℕ) :
    entry i (component j x) = if i = j then ⟪x,axis i⟫_ℝ else 0 := by
  rw [component,smulRight_apply,map_smul,entry,innerSL_apply,innerSL_apply,
    smul_eq_mul,orthonormal_iff_ite.mp basis.orthonormal]
  split
  · rename_i h
    rw [mul_one,h,real_inner_comm]
  · rw [mul_zero]

theorem entry_lift (x : RealTorusL2) (i : ℕ) :
    entry i (lift x) = ⟪x,axis i⟫_ℝ := by
  let L := (entry i).comp (ContinuousLinearMap.apply ℝ RealTorusL2 x)
  change L (∑' j,component j) = _
  rw [L.map_tsum summable_components]
  change (∑' j, entry i (component j x)) = _
  simp only [entry_component]
  rw [tsum_eq_single i (fun j hj => if_neg (Ne.symm hj)),if_pos rfl]

end Raw
end Critical.Tangent.Cylindrical

