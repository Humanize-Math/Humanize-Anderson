import PaperAlignment.CollarEnergy

noncomputable section
namespace Critical.Collar.General
open PAM4D FixedMass MeasureTheory Modes Readout Filter Topology
open scoped FixedMass InnerProductSpace ComplexConjugate
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 1300000

variable {A B T A' B' T' : Hamiltonian} {P R S R' S' : UnitTorusOperator}
  {t C L M H ρ : ℝ} {f k : UnitTorusL2}

def price (C H q : ℝ) := 15*H + 3*(C+1)*q

structure Side (T A B : Hamiltonian) (P R S : UnitTorusOperator)
    (t C ρ H : ℝ) where
  d : Zone T P t C
  bound : Bounds t C ρ H P
  right : Perturbation T A ρ H
  left : Perturbation T B ρ H
  dual : Dual A B
  primary : IsDomainInverse A R
  secondary : IsDomainInverse B S

namespace Side

variable (s : Side T A B P R S t C ρ H)
include s

theorem dual_estimate (v : UnitTorusL2) :
    X s.d ρ ⟨_,s.secondary.inDomain (P.adjoint v)⟩ ≤
      t*‖v‖*price C H (localNorm P R t) := by
  have ht := s.bound.ht
  have hd : Source s.d ρ (P.adjoint v) (t*‖v‖) := by
    have hh := s.d.direct ht v
    have hr := s.bound.hr
    intro u
    have h : t*‖v‖ * s.d.X u ≤ t*‖v‖ * X s.d ρ u :=
      mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (by positivity)) (by positivity)
    exact ⟨(hh u).1.trans h,(hh u).2.trans h⟩
  have he := estimate s.d s.bound s.left (by positivity) hd
    (s.secondary.apply_inverse (P.adjoint v))
  have hc := s.bound.hc
  refine he.trans ((add_le_add le_rfl (mul_le_mul_of_nonneg_left
    (localized P S ht v) (by positivity : 0 ≤ 3*(C+1)))).trans_eq ?_)
  rw [s.dual.norm s.primary s.secondary]
  unfold price
  ring

theorem response (hl : 0 ≤ L) (hf : Source s.d ρ f L) :
    ‖P (R f)‖ ≤ L*price C H (localNorm P R t) := by
  let v := P (R f)
  have he := (hf ⟨_,s.secondary.inDomain (P.adjoint v)⟩).1.trans
    (mul_le_mul_of_nonneg_left (s.dual_estimate v) hl)
  change t*‖⟪f,S (P.adjoint v)⟫_ℂ‖ ≤ _ at he
  rw [← s.dual.inverse s.primary s.secondary,ContinuousLinearMap.adjoint_inner_right,
    show P (R f) = v from rfl,inner_self_eq_norm_sq_to_K,norm_pow,
    RCLike.norm_ofReal,abs_of_nonneg (norm_nonneg _)] at he
  rcases (norm_nonneg v).eq_or_lt with hv|hv
  · have hh := zero_le_one.trans s.bound.hH
    have hc := s.bound.hc
    change ‖v‖ ≤ _
    rw [← hv]
    unfold price localNorm
    positivity
  · apply le_of_mul_le_mul_left _ (mul_pos s.bound.ht hv)
    change t*‖v‖*‖v‖ ≤ _
    convert he using 1 <;> ring

theorem single (hl : 0 ≤ L) (hm : 0 ≤ M) (hf : Source s.d ρ f L)
    (hk : Source s.d ρ k M) :
    t*‖⟪k,R f⟫_ℂ‖ ≤ M*L*price C H (price C H (localNorm P R t)) := by
  have hr := estimate s.d s.bound s.right hl hf (s.primary.apply_inverse f)
  have hc := s.bound.hc
  refine (hk ⟨_,s.primary.inDomain f⟩).1.trans
    ((mul_le_mul_of_nonneg_left (hr.trans (add_le_add le_rfl
      (mul_le_mul_of_nonneg_left (s.response hl hf) (by positivity : 0 ≤ 3*(C+1))))) hm).trans_eq ?_)
  unfold price
  ring

theorem pair (s' : Side T' A' B' P R' S' t C ρ H)
    (hl : 0 ≤ L) (hm : 0 ≤ M)
    (u v : UnitTorusDomain) (hu : A u = A' u) (hv : B v = B' v)
    (hf : Source s.d ρ (f-A u) L) (hk : Source s.d ρ (k-B v) M)
    (hf' : Source s'.d ρ (f-A' u) L) (hk' : Source s'.d ρ (k-B' v) M) :
    t*‖⟪k,(R'-R) f⟫_ℂ‖ ≤ M*L*
      (price C H (price C H (localNorm P R' t)) + price C H (price C H (localNorm P R t))) := by
  rw [cancel s.dual s'.dual s.primary s'.primary u v hu hv,
    ContinuousLinearMap.sub_apply,inner_sub_right,mul_add]
  rw [← hu] at hf'
  rw [← hv] at hk'
  refine (mul_le_mul_of_nonneg_left (norm_sub_le _ _) s.bound.ht.le).trans ?_
  rw [mul_add]
  exact add_le_add (s'.single hl hm hf' hk') (s.single hl hm hf hk)

end Side
end Critical.Collar.General
