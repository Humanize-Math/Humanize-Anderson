import Critical.TransitArcGreenCollar

noncomputable section
namespace Critical.Collar
open PAM4D FixedMass MeasureTheory Modes Readout Filter Topology
open scoped FixedMass InnerProductSpace ComplexConjugate
local instance arcGreenCommFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 370000

variable {A B : Readout.Hamiltonian} {P R S : UnitTorusOperator}
  {t C L K : ℝ} {f k : UnitTorusL2}
  {u v : UnitTorusDomain}

namespace Geometry
variable (d : Geometry A P t C K)

theorem shared_identity
    (hb : ∀ u v : UnitTorusDomain, ⟪B u,(v:UnitTorusL2)⟫_ℂ = ⟪(u:UnitTorusL2),B v⟫_ℂ)
    (he : d.Same B) (u v : UnitTorusDomain) :
    comm (boost A t) d.ext u v =
      (t:ℂ)*(⟪A u,(d.ext v:UnitTorusL2)⟫_ℂ-⟪(d.ext u:UnitTorusL2),B v⟫_ℂ) := by
  simp only [comm,boost,LinearMap.add_apply,LinearMap.smul_apply,Submodule.subtype_apply,
    inner_add_left,inner_smul_left,Complex.conj_ofReal,d.self u v,←he.2 u,hb]
  ring

theorem shared_comparison (ht : 0 < t) (hc : 0 ≤ C) (hp : ‖P‖ ≤ 1) (hk : 0 ≤ K)
    (ha : ∀ u v : UnitTorusDomain, ⟪A u,(v:UnitTorusL2)⟫_ℂ = ⟪(u:UnitTorusL2),A v⟫_ℂ)
    (hb : ∀ u v : UnitTorusDomain, ⟪B u,(v:UnitTorusL2)⟫_ℂ = ⟪(u:UnitTorusL2),B v⟫_ℂ)
    (hg : Positive (boost A t)) (he : d.Same B) (u v : UnitTorusDomain) :
    t*‖⟪A u,(v:UnitTorusL2)⟫_ℂ-⟪(u:UnitTorusL2),B v⟫_ℂ‖ ≤
      t*(‖A u‖*‖P v‖+‖P u‖*‖B v‖) +
        2*K*(t*‖A u‖+(C+1)*‖P u‖)*(t*‖B v‖+(C+1)*‖P v‖) := by
  have hh := d.shared_comm ht hc hp hk ha hb hg he u v
  rw [d.shared_identity hb he,norm_mul,Complex.norm_real,Real.norm_of_nonneg ht.le] at hh
  let L := ⟪A u,(v:UnitTorusL2)-(d.ext v:UnitTorusL2)⟫_ℂ
  let R := ⟪(u:UnitTorusL2)-(d.ext u:UnitTorusL2),B v⟫_ℂ
  have hL : ‖L‖ ≤ ‖A u‖ * ‖P v‖ := (norm_inner_le_norm _ _).trans
    (mul_le_mul_of_nonneg_left (d.inside v) (norm_nonneg _))
  have hR : ‖R‖ ≤ ‖P u‖ * ‖B v‖ := (norm_inner_le_norm _ _).trans
    (mul_le_mul_of_nonneg_right (d.inside u) (norm_nonneg _))
  have e : ⟪A u,(v:UnitTorusL2)⟫_ℂ-⟪(u:UnitTorusL2),B v⟫_ℂ =
      L-R+(⟪A u,(d.ext v:UnitTorusL2)⟫_ℂ-⟪(d.ext u:UnitTorusL2),B v⟫_ℂ) := by
    unfold L R
    rw [inner_sub_left,inner_sub_right]
    ring
  rw [e]
  refine (mul_le_mul_of_nonneg_left (norm_add_le _ _) ht.le).trans ?_
  rw [mul_add]
  exact add_le_add (mul_le_mul_of_nonneg_left
    ((norm_sub_le _ _).trans (add_le_add hL hR)) ht.le) hh

end Geometry
end Critical.Collar
