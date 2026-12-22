import Critical.AveragePolar

/-! A fixed finite-dimensional projection costs at most the square
of its rank. The argument works for complex projections. -/
noncomputable section
namespace Critical.LocalAverage
open PAM4D FixedMass MeasureTheory Modes Readout Filter Topology
open scoped FixedMass InnerProductSpace ComplexConjugate
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 470000

variable (S : Submodule ℂ UnitTorusL2) [FiniteDimensional ℂ S]

def proj : UnitTorusOperator := S.subtypeL.comp S.orthogonalProjection

def vec (i : Fin (Module.finrank ℂ S)) := (stdOrthonormalBasis ℂ S i : UnitTorusL2)

theorem vec_norm (i) : ‖vec S i‖ = 1 :=
  (stdOrthonormalBasis ℂ S).orthonormal.norm_eq_one i

theorem proj_norm : ‖proj S‖ ≤ 1 := by
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun f => ?_
  exact (S.orthogonalProjection.le_opNorm f).trans
    (mul_le_mul_of_nonneg_right S.orthogonalProjection_norm_le (norm_nonneg _))

theorem proj_repr (f : UnitTorusL2) :
    proj S f = ∑ i, ⟪vec S i,f⟫_ℂ • vec S i := by
  let e := stdOrthonormalBasis ℂ S
  have hh := congrArg S.subtype (e.sum_repr' (S.orthogonalProjection f))
  rw [map_sum] at hh
  refine hh.symm.trans (Finset.sum_congr rfl fun i _ => ?_)
  change ⟪e i,S.orthogonalProjection f⟫_ℂ • vec S i = _
  rw [S.inner_orthogonalProjection_eq_of_mem_left]
  rfl

theorem proj_estimate (f : UnitTorusL2) :
    ‖proj S f‖ ≤ ∑ i, ‖⟪vec S i,f⟫_ℂ‖ := by
  rw [proj_repr]
  refine (norm_sum_le _ _).trans_eq ?_
  simp only [norm_smul,vec_norm,mul_one]

theorem compressed (T : UnitTorusOperator) :
    ‖proj S * T * proj S‖ ≤ ∑ j, ∑ i, ‖⟪vec S i,T (vec S j)⟫_ℂ‖ := by
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun f => ?_
  change ‖proj S (T (proj S f))‖ ≤ _
  rw [proj_repr S f,map_sum,map_sum,Finset.sum_mul]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => ?_)
  rw [map_smul,map_smul,norm_smul,mul_comm]
  exact mul_le_mul (proj_estimate S _) ((norm_inner_le_norm (vec S j) f).trans
    (by rw [vec_norm,one_mul])) (norm_nonneg _) (by positivity)

variable {A : ℝ → UnitTorusOperator} {B : ℝ}

theorem Average.compressed (h : Average A B) (hc : Continuous A) :
    (∫ t in Set.Icc (-1:ℝ) 1, ‖proj S * A t * proj S‖) ≤
      (Module.finrank ℂ S:ℝ)^2 * (4*B) := by
  let f (j i : Fin (Module.finrank ℂ S)) (t : ℝ) := ‖⟪vec S i,A t (vec S j)⟫_ℂ‖
  let μ : Measure ℝ := volume.restrict (Set.Icc (-1:ℝ) 1)
  have hi (j i) : Integrable (f j i) μ := int_entry hc _ _
  have hj (j) : Integrable (fun t => ∑ i, f j i t) μ :=
    integrable_finset_sum _ (fun i _ => hi j i)
  have hu : Continuous (fun t => ‖proj S * A t * proj S‖) :=
    ((continuous_const.mul hc).mul continuous_const).norm
  refine (integral_mono hu.continuousOn.integrableOn_Icc
    (integrable_finset_sum _ fun j _ => hj j) (fun t => LocalAverage.compressed S (A t))).trans ?_
  rw [integral_finset_sum _ (fun j _ => hj j)]
  have he : (∑ _j : Fin (Module.finrank ℂ S), ∑ _i : Fin (Module.finrank ℂ S), 4*B) =
      (Module.finrank ℂ S:ℝ)^2 * (4*B) := by
    simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
    ring
  refine le_trans ?_ he.le
  apply Finset.sum_le_sum
  intro j _
  rw [integral_finset_sum _ (fun i _ => hi j i)]
  exact Finset.sum_le_sum fun i _ => h.pair hc (vec_norm S i).le (vec_norm S j).le

end Critical.LocalAverage
