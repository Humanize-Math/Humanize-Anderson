import Critical.NodeZone

/-! Exact resolvent identities at the bounded perturbation.
The same nonlocal operator is added to both displaced Hamiltonians. -/
noncomputable section
namespace Critical.Collar.Node
open PAM4D FixedMass MeasureTheory Modes Readout Filter Topology
open scoped FixedMass InnerProductSpace ComplexConjugate
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 530000

variable {A B : Readout.Hamiltonian} {P R S : UnitTorusOperator}
  {t C L : ℝ} {f k : UnitTorusL2}
variable {T W : UnitTorusOperator} {σ H : ℝ}

def drive (A : Hamiltonian) (W : UnitTorusOperator) : Hamiltonian :=
  A + W.toLinearMap.comp UnitTorusDomain.subtype

theorem drive_apply (u : UnitTorusDomain) : drive A W u = A u + W u := rfl

theorem drive_dual (h : Dual A B) (W : UnitTorusOperator) :
    Dual (drive A W) (drive B W.adjoint) := by
  intro u v
  rw [drive_apply,drive_apply,inner_add_left,inner_add_right,h,
    ContinuousLinearMap.adjoint_inner_right]

theorem update (hr : IsDomainInverse A R) (ht : IsDomainInverse (drive A W) T)
    (hb : ‖T‖ ≤ σ⁻¹) (hh : 1 + ‖W‖*σ⁻¹ ≤ H) : Update R T W σ H := by
  refine ⟨?_,?_,hb,hh⟩
  · intro f
    have he := ht.apply_inverse f
    rw [drive_apply] at he
    have h := congrArg R he
    rw [map_add,hr.inverse_apply] at h
    exact eq_sub_of_add_eq h
  · intro f
    have he := ht.inverse_apply ⟨_,hr.inDomain f⟩
    rw [drive_apply,hr.apply_inverse,map_add] at he
    exact eq_sub_of_add_eq he

theorem drive_residual (M A : Hamiltonian) (W : UnitTorusOperator) (χ : UnitTorusDomain → UnitTorusDomain)
    (u : UnitTorusDomain) :
    drive M W u - drive A W (χ u) =
      (M u-A (χ u)) + W ((u:UnitTorusL2)-χ u) := by
  rw [drive_apply,drive_apply,map_sub]
  abel

theorem controlled {M N : Hamiltonian} (χ : UnitTorusDomain → UnitTorusDomain) (u v : UnitTorusDomain)
    (d : Zone A P t C) (e : Zone B P t C)
    (ht : 0 < t) (hs : 0 < σ) (hu : t*σ ≤ 1) (hc : 0 ≤ C) (hl : 0 ≤ L)
    (h : Dual A B) (ha : IsDomainInverse A R) (hb : IsDomainInverse B S)
    (hd : d.cut = e.cut) (hf : d.Source (M u-A (χ u)) L)
    (hk : e.Source (N v-B (χ v)) L)
    (hm : Absorbs A σ) (up : Update R T W σ H)
    (hp : ‖(u:UnitTorusL2)-χ u‖ ≤ L) (hq : ‖(v:UnitTorusL2)-χ v‖ ≤ L) :
    t*‖⟪drive N W.adjoint v - drive B W.adjoint (χ v),
      T (drive M W u - drive A W (χ u))⟫_ℂ‖ ≤
      (1+8*H^2)*(L*L*factor C (factor C (localNorm P R t))) := by
  rw [drive_residual,drive_residual]
  refine charge d e ht hs hu hc hl h ha hb hd (e.transfer d h.flip hd.symm hf)
    (d.transfer e h hd hk) hm up ?_ ?_
  · exact (W.le_opNorm _).trans (mul_le_mul_of_nonneg_left hp (norm_nonneg _))
  · refine (W.adjoint.le_opNorm _).trans ?_
    rw [ContinuousLinearMap.adjoint.norm_map]
    exact mul_le_mul_of_nonneg_left hq (norm_nonneg _)

end Critical.Collar.Node
