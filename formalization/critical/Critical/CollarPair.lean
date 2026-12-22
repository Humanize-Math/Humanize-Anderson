import Critical.CollarDual

/-! The two local inverse norms enter additively. The effective
residuals are formed once for both insertions, before taking norms. -/
noncomputable section
namespace Critical.Collar
open PAM4D FixedMass MeasureTheory Modes Readout Filter Topology
open scoped FixedMass InnerProductSpace ComplexConjugate
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 410000

variable {A B : Readout.Hamiltonian} {P R S : UnitTorusOperator}
  {t C L : ℝ} {f k : UnitTorusL2}
variable {A' B' : Readout.Hamiltonian} {R' S' : UnitTorusOperator} {M : ℝ}

theorem Zone.transfer (d : Zone A P t C) (e : Zone B P t C)
    (h : Dual A B) (hz : d.cut = e.cut) (hf : e.Source f L) : d.Source f L := by
  have he (u : UnitTorusDomain) : energy A t u = energy B t u := by
    have hh := h u u
    rw [← inner_conj_symm (𝕜 := ℂ) (u:UnitTorusL2) (B u)] at hh
    unfold energy
    rw [hh,Complex.conj_re]
  intro u
  unfold X
  rw [hz,he]
  exact hf u

theorem Zone.single (d : Zone A P t C) (e : Zone B P t C)
    (ht : 0 < t) (hc : 0 ≤ C) (hl : 0 ≤ L) (hm : 0 ≤ M)
    (h : Dual A B) (ha : IsDomainInverse A R) (hb : IsDomainInverse B S)
    (hd : d.cut = e.cut) (hf : e.Source f L) (hk : d.Source k M) :
    t*‖⟪k,R f⟫_ℂ‖ ≤ M*L*factor C (factor C (localNorm P R t)) := by
  have hp := e.response ht hc hl h ha hb hf
  have hr := d.estimate ht hc hl (d.transfer e h hd hf) (ha.apply_inverse f)
  refine (hk ⟨_,ha.inDomain f⟩).1.trans
    ((mul_le_mul_of_nonneg_left (hr.trans (add_le_add le_rfl
      (mul_le_mul_of_nonneg_left hp (by positivity : 0 ≤ C+3)))) hm).trans_eq ?_)
  unfold factor
  ring

theorem cancel (h : Dual A B) (h' : Dual A' B')
    (ha : IsDomainInverse A R) (ha' : IsDomainInverse A' R')
    (u v : UnitTorusDomain) (hu : A u = A' u) (hv : B v = B' v) (f k : UnitTorusL2) :
    ⟪k,(R'-R) f⟫_ℂ = ⟪k-B v,(R'-R) (f-A u)⟫_ℂ := by
  have he : (R'-R) (A u) = 0 := by
    rw [ContinuousLinearMap.sub_apply,ha.inverse_apply,hu,ha'.inverse_apply,sub_self]
  have hh : ⟪B v,R f⟫_ℂ = ⟪(v:UnitTorusL2),f⟫_ℂ := by
    have hh := h.flip v ⟨_,ha.inDomain f⟩
    rwa [ha.apply_inverse] at hh
  have hh' : ⟪B v,R' f⟫_ℂ = ⟪(v:UnitTorusL2),f⟫_ℂ := by
    have hh' := h'.flip v ⟨_,ha'.inDomain f⟩
    rw [hv]
    rwa [ha'.apply_inverse] at hh'
  rw [map_sub,he,sub_zero,inner_sub_left,ContinuousLinearMap.sub_apply,inner_sub_right
    (B v),hh,hh',sub_self,sub_zero]

theorem pair (d : Zone A P t C) (e : Zone B P t C)
    (d' : Zone A' P t C) (e' : Zone B' P t C)
    (ht : 0 < t) (hc : 0 ≤ C) (hl : 0 ≤ L) (hm : 0 ≤ M)
    (h : Dual A B) (h' : Dual A' B')
    (ha : IsDomainInverse A R) (hb : IsDomainInverse B S)
    (ha' : IsDomainInverse A' R') (hb' : IsDomainInverse B' S')
    (u v : UnitTorusDomain) (hu : A u = A' u) (hv : B v = B' v)
    (hd : d.cut = e.cut) (hf : e.Source (f-A u) L) (hk : d.Source (k-B v) M)
    (hd' : d'.cut = e'.cut) (hf' : e'.Source (f-A' u) L) (hk' : d'.Source (k-B' v) M) :
    t*‖⟪k,(R'-R) f⟫_ℂ‖ ≤ M*L*
      (factor C (factor C (localNorm P R' t)) + factor C (factor C (localNorm P R t))) := by
  rw [cancel h h' ha ha' u v hu hv,ContinuousLinearMap.sub_apply,inner_sub_right,mul_add]
  rw [← hu] at hf'
  rw [← hv] at hk'
  refine (mul_le_mul_of_nonneg_left (norm_sub_le _ _) ht.le).trans ?_
  rw [mul_add]
  exact add_le_add (d'.single e' ht hc hl hm h' ha' hb' hd' hf' hk')
    (d.single e ht hc hl hm h ha hb hd hf hk)

end Critical.Collar
