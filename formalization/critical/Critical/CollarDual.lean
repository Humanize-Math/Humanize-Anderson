import Critical.CollarZone

/-! No real-basis assumption is needed for the two-sided estimate.
We use the opposite sign of the damping for the left input. -/
noncomputable section
namespace Critical.Collar
open PAM4D FixedMass MeasureTheory Modes Readout Filter Topology
open scoped FixedMass InnerProductSpace ComplexConjugate
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 410000

variable {A B : Readout.Hamiltonian} {P R S : UnitTorusOperator}
  {t C L : ℝ} {f k : UnitTorusL2}

def Dual (A B : Readout.Hamiltonian) : Prop :=
  ∀ u v : UnitTorusDomain, ⟪A u,(v:UnitTorusL2)⟫_ℂ = ⟪(u:UnitTorusL2),B v⟫_ℂ

theorem Dual.flip (h : Dual A B) : Dual B A := by
  intro u v
  rw [← inner_conj_symm,← h v u,inner_conj_symm]

theorem Dual.inverse (h : Dual A B) (ha : IsDomainInverse A R) (hb : IsDomainInverse B S)
    (f k : UnitTorusL2) : ⟪R f,k⟫_ℂ = ⟪f,S k⟫_ℂ := by
  have he := h ⟨_,ha.inDomain f⟩ ⟨_,hb.inDomain k⟩
  rw [ha.apply_inverse,hb.apply_inverse] at he
  exact he.symm

def localNorm (P R : UnitTorusOperator) (t : ℝ) :=
  ‖t⁻¹ • (P*R*P.adjoint)‖

theorem Dual.norm (h : Dual A B) (ha : IsDomainInverse A R) (hb : IsDomainInverse B S)
    (P : UnitTorusOperator) (t : ℝ) : localNorm P S t = localNorm P R t := by
  have he : (P*S*P.adjoint) = (P*R*P.adjoint).adjoint := by
    refine ContinuousLinearMap.ext fun f => ext_inner_left ℂ fun g => ?_
    rw [ContinuousLinearMap.adjoint_inner_right]
    change ⟪g,P (S (P.adjoint f))⟫_ℂ = ⟪P (R (P.adjoint g)),f⟫_ℂ
    rw [← ContinuousLinearMap.adjoint_inner_left,← h.inverse ha hb,
      ContinuousLinearMap.adjoint_inner_right]
  unfold localNorm
  rw [he,← Complex.coe_smul,← Complex.coe_smul,norm_smul,norm_smul,
    ContinuousLinearMap.adjoint.norm_map]

theorem localized (P R : UnitTorusOperator) (ht : 0 < t) (v : UnitTorusL2) :
    ‖P (R (P.adjoint v))‖ ≤ t*localNorm P R t*‖v‖ := by
  unfold localNorm
  rw [← Complex.coe_smul,norm_smul,Complex.norm_real,Real.norm_of_nonneg (by positivity),
    mul_inv_cancel_left₀ ht.ne']
  exact (P*R*P.adjoint).le_opNorm v

def factor (C q : ℝ) := 2+(C+3)*q

theorem Zone.dual_bound (d : Zone B P t C) (ht : 0 < t) (hc : 0 ≤ C)
    (h : Dual A B) (ha : IsDomainInverse A R) (hb : IsDomainInverse B S)
    (v : UnitTorusL2) :
    d.X ⟨_,hb.inDomain (P.adjoint v)⟩ ≤ t*‖v‖*factor C (localNorm P R t) := by
  have he := d.estimate ht hc (by positivity) (d.direct ht v) (hb.apply_inverse (P.adjoint v))
  refine he.trans ((add_le_add le_rfl
    (mul_le_mul_of_nonneg_left (localized P S ht v) (by positivity : 0 ≤ C+3))).trans_eq ?_)
  rw [h.norm ha hb]
  unfold factor
  ring

theorem Zone.response (d : Zone B P t C) (ht : 0 < t) (hc : 0 ≤ C) (hl : 0 ≤ L)
    (h : Dual A B) (ha : IsDomainInverse A R) (hb : IsDomainInverse B S)
    (hf : d.Source f L) :
    ‖P (R f)‖ ≤ L*factor C (localNorm P R t) := by
  let v := P (R f)
  have he := (hf ⟨_,hb.inDomain (P.adjoint v)⟩).1.trans
    (mul_le_mul_of_nonneg_left (d.dual_bound ht hc h ha hb v) hl)
  change t*‖⟪f,S (P.adjoint v)⟫_ℂ‖ ≤ _ at he
  rw [← h.inverse ha hb,ContinuousLinearMap.adjoint_inner_right,
    show P (R f) = v from rfl,inner_self_eq_norm_sq_to_K,norm_pow,
    RCLike.norm_ofReal,abs_of_nonneg (norm_nonneg _)] at he
  rcases (norm_nonneg v).eq_or_lt with hv|hv
  · change ‖v‖ ≤ _
    rw [← hv]
    unfold factor localNorm
    positivity
  · apply le_of_mul_le_mul_left _ (mul_pos ht hv)
    change t*‖v‖*‖v‖ ≤ _
    convert he using 1 <;> ring

end Critical.Collar
