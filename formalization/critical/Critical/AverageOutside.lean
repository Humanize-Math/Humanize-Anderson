import Critical.AverageRow

/-! A single projection controls both sides of the resolvent. For the
opposite order take the Hilbert space adjoint, reversing the sign of
the imaginary displacement. -/
noncomputable section
namespace Critical.LocalAverage
open PAM4D FixedMass MeasureTheory Modes Readout Filter Topology
open scoped FixedMass InnerProductSpace ComplexConjugate
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 470000

variable (S : Submodule ℂ UnitTorusL2) [FiniteDimensional ℂ S]
  {P R U L K : UnitTorusOperator} {σ D t : ℝ} {a v : ℂ}

theorem outside (hp : ‖P‖ ≤ 1) (hs : 0 < σ) (ht : 0 < t)
    (hu : ‖U‖ ≤ D*t) (hr : ‖R‖ ≤ σ⁻¹) (hv : ‖v‖ ≤ σ) (ha : ‖a‖*(D*t) ≤ 1/8)
    (hk : ‖P*U*L-K‖ ≤ t*σ) (he : ∀ f, K f ∈ S)
    (h : R-U = U * (L + v • (1:UnitTorusOperator) + a • (P.adjoint*P)) * R) :
    ‖(1-proj S)*(t⁻¹ • (P*R*P.adjoint))‖ ≤ 2*(2*D+1) + ‖t⁻¹ • (P*R*P.adjoint)‖/4 := by
  have hz : (1-proj S)*K = 0 := by
    refine ContinuousLinearMap.ext fun f => ?_
    change K f - (S.orthogonalProjection (K f):UnitTorusL2) = 0
    exact sub_eq_zero.mpr (Submodule.orthogonalProjection_eq_self_iff.mpr (he f)).symm
  have h₀ : ‖(1:UnitTorusOperator)‖ ≤ 1 :=
    ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun f => by rw [ContinuousLinearMap.one_apply,one_mul]
  have hb : ‖(1:UnitTorusOperator)-proj S‖ ≤ 2 :=
    (norm_sub_le _ _).trans (by linarith only [h₀,proj_norm S])
  let J := P*R*P.adjoint
  have hv' : (1-proj S)*(J-K*R*P.adjoint) = (1-proj S)*J := by
    rw [mul_sub,← mul_assoc (1-proj S) (K*R),← mul_assoc (1-proj S) K,hz,zero_mul,zero_mul,sub_zero]
  have sc (A : UnitTorusOperator) : ‖t⁻¹ • A‖ = t⁻¹*‖A‖ := by
    rw [← Complex.coe_smul,norm_smul,Complex.norm_real,Real.norm_of_nonneg (inv_nonneg.mpr ht.le)]
  rw [mul_smul_comm,sc,sc,← hv']
  refine (mul_le_mul_of_nonneg_left ((norm_mul_le _ _).trans
    (mul_le_mul hb (row hp hs hu hr hv ha hk h) (norm_nonneg _) (by norm_num)))
      (inv_nonneg.mpr ht.le)).trans_eq ?_
  field_simp
  ring

private theorem adj_mul (A B : UnitTorusOperator) : (A*B).adjoint = B.adjoint*A.adjoint :=
  ContinuousLinearMap.adjoint_comp A B

private theorem adj_one : (1:UnitTorusOperator).adjoint = 1 := star_one _

private theorem op_adj (A : UnitTorusOperator) : ‖A‖ = ‖A.adjoint‖ :=
  (ContinuousLinearMap.adjoint.norm_map A).symm

private theorem flip_side (t : ℝ) (P R : UnitTorusOperator) :
    (t⁻¹ • (P*R*P.adjoint)).adjoint = t⁻¹ • (P*R.adjoint*P.adjoint) := by
  rw [← Complex.coe_smul,map_smulₛₗ,Complex.conj_ofReal,Complex.coe_smul,
    adj_mul,adj_mul,ContinuousLinearMap.adjoint_adjoint,mul_assoc]

private theorem reverse_id (hU : U.adjoint = U) (hL : L.adjoint = L)
    (h : R-U = R * (L + v • (1:UnitTorusOperator) + a • (P.adjoint*P)) * U) :
    R.adjoint-U = U * (L + conj v • (1:UnitTorusOperator) + conj a • (P.adjoint*P)) * R.adjoint := by
  have hh := congrArg (fun A : UnitTorusOperator => A.adjoint) h
  simp only [map_sub,map_add,adj_mul,map_smulₛₗ,adj_one,ContinuousLinearMap.adjoint_adjoint,
    hU,hL,mul_assoc] at hh ⊢
  exact hh

theorem outside_right (hp : ‖P‖ ≤ 1) (hs : 0 < σ) (ht : 0 < t)
    (hu : ‖U‖ ≤ D*t) (hr : ‖R‖ ≤ σ⁻¹) (hv : ‖v‖ ≤ σ) (ha : ‖a‖*(D*t) ≤ 1/8)
    (hk : ‖P*U*L-K‖ ≤ t*σ) (he : ∀ f, K f ∈ S)
    (hU : U.adjoint = U) (hL : L.adjoint = L)
    (h : R-U = R * (L + v • (1:UnitTorusOperator) + a • (P.adjoint*P)) * U) :
    ‖(t⁻¹ • (P*R*P.adjoint))*(1-proj S)‖ ≤ 2*(2*D+1) + ‖t⁻¹ • (P*R*P.adjoint)‖/4 := by
  have hr' : ‖R.adjoint‖ ≤ σ⁻¹ := (op_adj R).ge.trans hr
  have hv' : ‖conj v‖ ≤ σ := by rwa [Complex.norm_conj]
  have ha' : ‖conj a‖*(D*t) ≤ 1/8 := by rwa [Complex.norm_conj]
  have h' := outside S hp hs ht hu hr' hv' ha' hk he (reverse_id hU hL h)
  have he' : (proj S).adjoint = proj S := (orthogonalProjection_isSelfAdjoint S).adjoint_eq
  rw [op_adj (_ * (1-proj S)),op_adj (t⁻¹ • (P*R*P.adjoint)),adj_mul,map_sub,adj_one,
    he',flip_side]
  exact h'

end Critical.LocalAverage
