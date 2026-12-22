import Critical.CollarCommute

/-! Exact residual formula for a scalar displacement on the collar.
The cutoff is applied to the refreshed solution before the inverse is
changed. The displacement enters only via the localized multiplier. -/
noncomputable section
namespace Critical.Collar
open PAM4D FixedMass MeasureTheory Modes Readout Filter Topology
open scoped FixedMass InnerProductSpace ComplexConjugate
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 410000

variable {A B : Readout.Hamiltonian} {P R S : UnitTorusOperator}
  {t C L : ℝ} {f k : UnitTorusL2}
variable {M H : Readout.Hamiltonian} {χ : Cut} {a K : ℝ} {d : Zone A P t C}

/-- M is the refreshed operator with scalar damping, H its positive
form with damping removed. On the region of agreement only the
displacement separates A from M. -/
structure Agreement (d : Zone A P t C) (M H : Readout.Hamiltonian) (χ : Cut)
    (a K : ℝ) : Prop where
  strip : Strip d H χ K
  local_eq : ∀ u, A (χ u) = M (χ u) - (a:ℂ) • P.adjoint (P (χ u))
  scaled : ∀ u z, comm H χ u z = (t:ℂ)*comm M χ u z
  inside : ∀ u : UnitTorusDomain, ‖(u:UnitTorusL2)-(χ u:UnitTorusL2)‖ ≤ ‖P u‖
  outside : ∀ u, ‖P (χ u)‖ ≤ ‖P u‖

namespace Agreement
variable (h : Agreement d M H χ a K)
include h

theorem residual (u z : UnitTorusDomain) :
    (t:ℂ)*⟪M u-A (χ u),(z:UnitTorusL2)⟫_ℂ =
      comm H χ u z + (t:ℂ)*⟪M u,(z:UnitTorusL2)-(χ z:UnitTorusL2)⟫_ℂ +
        ((t*a:ℝ):ℂ)*⟪P (χ u),P z⟫_ℂ := by
  rw [h.local_eq u,h.scaled u z,comm,inner_sub_left,inner_sub_left,
    inner_smul_left,Complex.conj_ofReal,ContinuousLinearMap.adjoint_inner_left,
    inner_sub_right,Complex.ofReal_mul]
  ring

theorem residual_bound (ht : 0 < t) (ha : 0 ≤ a) (hu : t*a ≤ 1) (u z : UnitTorusDomain) :
    t*‖⟪M u-A (χ u),(z:UnitTorusL2)⟫_ℂ‖ ≤
      ‖comm H χ u z‖ + (t*‖M u‖+‖P u‖)*‖P z‖ := by
  nth_rw 1 [← Real.norm_of_nonneg ht.le]
  rw [← Complex.norm_real,← norm_mul,h.residual]
  refine (norm_add_le _ _).trans ((add_le_add (norm_add_le _ _) le_rfl).trans ?_)
  rw [add_assoc,norm_mul,norm_mul,Complex.norm_real,Complex.norm_real,
    Real.norm_of_nonneg ht.le,Real.norm_of_nonneg (mul_nonneg ht.le ha),add_mul,mul_assoc t ‖M u‖]
  refine add_le_add le_rfl (add_le_add (mul_le_mul_of_nonneg_left
    ((norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left (h.inside z)
      (norm_nonneg _))) ht.le) ?_)
  exact (mul_le_of_le_one_left (norm_nonneg _) hu).trans
    ((norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right (h.outside u) (norm_nonneg _)))

theorem source (ht : 0 < t) (ha : 0 ≤ a) (hu : t*a ≤ 1) (hk : 0 ≤ K) (u : UnitTorusDomain)
    (he : 2*K*Real.sqrt (diag H (d.cut u)) + (t*‖M u‖+‖P u‖) ≤ L) :
    d.Source (M u-A (χ u)) L := by
  intro z
  have hh (v : UnitTorusDomain) (hv : ‖P v‖ ≤ ‖P z‖) (hc : comm H χ u v = comm H χ u z) :
      t*‖⟪M u-A (χ u),(v:UnitTorusL2)⟫_ℂ‖ ≤ L*d.X z := by
    refine (h.residual_bound ht ha hu u v).trans ?_
    rw [hc]
    have hn := (norm_nonneg _).trans (d.le_X z)
    refine le_trans ?_ (mul_le_mul_of_nonneg_right he hn)
    rw [add_mul _ _ (d.X z)]
    exact add_le_add (h.strip.estimate hk u z)
      (mul_le_mul_of_nonneg_left (hv.trans (d.le_X z)) (by positivity))
  exact ⟨hh z le_rfl rfl,hh _ (d.twice z)
    ((h.strip.support u z).trans (h.strip.support u (d.cut z))).symm⟩

end Agreement
end Critical.Collar
