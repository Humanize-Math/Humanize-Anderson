import Critical.WardResponse

/-! Uniform control of truncated Fourier vectors, including
non-symmetric truncations, by orthogonal projection. -/
noncomputable section
namespace Critical.Trajectory.FirstContact.Outer
open PAM4D FixedMass MeasureTheory Modes Stay Filter Topology
open scoped FixedMass InnerProductSpace ComplexConjugate
local instance partialResponseFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 230000
variable {Ω : Type*} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  (φ : UnitTorusMollifier)
  (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
  (i : Cutoff) (k : Grid 4)
local notation "μ" => (P : Measure Ω)
open TwoLoop.Return

local notation "I" => Grid 4
variable {Q : KineticMatrix} {τ N K a c : ℝ} {p : TwoLoop.Endpoint}
open Shield.Alarm.Mass

theorem projected_norm (f : UnitTorusL2) (s : Finset I) :
    ‖∑ j ∈ s, (torusOperatorFourierBasis 1).repr f j • torusOperatorMode 1 j‖ ≤ ‖f‖ := by
  let v := ∑ j ∈ s, (torusOperatorFourierBasis 1).repr f j • torusOperatorMode 1 j
  have hh (j : I) (hj : j ∈ s) : ⟪torusOperatorMode 1 j,v⟫_ℂ =
      ⟪torusOperatorMode 1 j,f⟫_ℂ := by
    simp only [v,inner_sum,inner_smul_right,
      orthonormal_iff_ite.mp (torusOperatorMode_orthonormal 1),mul_ite,mul_one,mul_zero,
      Finset.sum_ite_eq,if_pos hj,HilbertBasis.repr_apply_apply,torusOperatorFourierBasis_apply]
  have he : ⟪v,v⟫_ℂ = ⟪v,f⟫_ℂ := by
    conv => lhs; lhs; unfold v
    conv => rhs; lhs; unfold v
    rw [sum_inner,sum_inner]
    exact Finset.sum_congr rfl fun j hj => by rw [inner_smul_left,inner_smul_left,hh j hj]
  have hl : ‖⟪v,f⟫_ℂ‖ ≤ ‖v‖*‖f‖ := norm_inner_le_norm v f
  rw [← he,inner_self_eq_norm_sq_to_K, norm_pow,RCLike.norm_ofReal,
    abs_of_nonneg (norm_nonneg _),sq] at hl
  rcases (norm_nonneg v).eq_or_lt with hz|hz
  · exact hz.symm.trans_le (norm_nonneg _)
  exact le_of_mul_le_mul_left hl hz

theorem response_le (h : matrixCube Q (1/8)) (ht : 0 < τ) (l : I) (x : Ω) :
    ‖response φ W i h τ l x‖ ≤ τ*‖φ.sample W i.ε x‖ := by
  have hk : ‖green (matrixHeat Q h) τ‖ ≤ τ := by
    unfold Shield.Alarm.Mass.green RealAxis.HeatSymbol.shortGreen
    refine (torusFourierMultiplier_norm_le _ _ _).trans_eq ?_
    simp only [RealAxis.HeatSymbol.time,neg_neg,Real.exp_log (Real.sqrt_pos.mpr ht),
      Real.sq_sqrt ht.le]
  have hm := (torusMultiplication (φ.sample W i.ε x)).le_opNorm (torusOperatorMode 1 l)
  rw [(torusOperatorMode_orthonormal 1).norm_eq_one l,mul_one] at hm
  exact ((green (matrixHeat Q h) τ).le_opNorm _).trans
    (mul_le_mul hk (hm.trans (torusMultiplication_norm_le _)) (norm_nonneg _) ht.le)

theorem partialResponse_le (h : matrixCube Q (1/8)) (ht : 0 < τ) (l : I) (s : Finset I) (x : Ω) :
    ‖partialResponse φ W i Q τ l s x‖ ≤ τ*‖φ.sample W i.ε x‖ := by
  have hh := projected_norm (response φ W i h τ l x) s
  simp_rw [response_repr φ W i _ h ht] at hh
  exact hh.trans (response_le φ W i h ht l x)

end Critical.Trajectory.FirstContact.Outer
