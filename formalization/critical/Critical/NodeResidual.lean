import Critical.NodeSupport

/-! The reference forcing only enters inside the flat part of
the annulus. This permits an arbitrary nonlocal W applied to the
reference solution. -/
noncomputable section
namespace Critical.Collar.Node
open PAM4D FixedMass MeasureTheory Modes Readout Filter Topology
open scoped FixedMass InnerProductSpace ComplexConjugate
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 530000

variable {A B : Readout.Hamiltonian} {P R S : UnitTorusOperator}
  {t C L : ℝ} {f k : UnitTorusL2}
variable {M H : Readout.Hamiltonian} {χ : Cut} {a K : ℝ} {d : Zone A P t C}
  (h : Agreement d M H χ a K)
  (hs : P.adjoint = P)
  (hi : ∀ z : UnitTorusDomain, P ((z:UnitTorusL2)-χ z) = (z:UnitTorusL2)-χ z)
include h hs hi

theorem interior_bound (ht : 0 < t) (ha : 0 ≤ a) (hu : t*a ≤ 1) (u z : UnitTorusDomain) :
    t*‖⟪M u-A (χ u),(z:UnitTorusL2)⟫_ℂ‖ ≤
      ‖comm H χ u z‖ + (t*‖P (M u)‖+‖P u‖)*‖P z‖ := by
  nth_rw 1 [← Real.norm_of_nonneg ht.le]
  rw [← Complex.norm_real,← norm_mul,h.residual]
  refine (norm_add_le _ _).trans ((add_le_add (norm_add_le _ _) le_rfl).trans ?_)
  rw [add_assoc,norm_mul,norm_mul,Complex.norm_real,Complex.norm_real,
    Real.norm_of_nonneg ht.le,Real.norm_of_nonneg (mul_nonneg ht.le ha),add_mul,mul_assoc t ‖P (M u)‖]
  have hb : ⟪M u,(z:UnitTorusL2)-χ z⟫_ℂ = ⟪P (M u),(z:UnitTorusL2)-χ z⟫_ℂ := by
    rw [← ContinuousLinearMap.adjoint_inner_right,hs,hi]
  rw [hb]
  refine add_le_add le_rfl (add_le_add (mul_le_mul_of_nonneg_left
    ((norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left (h.inside z)
      (norm_nonneg _))) ht.le) ?_)
  exact (mul_le_of_le_one_left (norm_nonneg _) hu).trans
    ((norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right (h.outside u) (norm_nonneg _)))

theorem local_source (ht : 0 < t) (ha : 0 ≤ a) (hu : t*a ≤ 1) (hk : 0 ≤ K) (u : UnitTorusDomain)
    (he : 2*K*Real.sqrt (diag H (d.cut u)) + (t*‖P (M u)‖+‖P u‖) ≤ L) :
    d.Source (M u-A (χ u)) L := by
  intro z
  have hh (v : UnitTorusDomain) (hv : ‖P v‖ ≤ ‖P z‖) (hc : comm H χ u v = comm H χ u z) :
      t*‖⟪M u-A (χ u),(v:UnitTorusL2)⟫_ℂ‖ ≤ L*d.X z := by
    refine (interior_bound h hs hi ht ha hu u v).trans ?_
    rw [hc]
    have hn := (norm_nonneg _).trans (d.le_X z)
    refine le_trans ?_ (mul_le_mul_of_nonneg_right he hn)
    rw [add_mul _ _ (d.X z)]
    exact add_le_add (h.strip.estimate hk u z)
      (mul_le_mul_of_nonneg_left (hv.trans (d.le_X z)) (by positivity))
  exact ⟨hh z le_rfl rfl,hh _ (d.twice z)
    ((h.strip.support u z).trans (h.strip.support u (d.cut z))).symm⟩


end Critical.Collar.Node
