import Critical.NodeResidual

/-! Local energy of the cut reference vector, using the forcing
only on the plateau. Both signs of the inverse use this lemma. -/
noncomputable section
namespace Critical.Collar.Node
open PAM4D FixedMass MeasureTheory Modes Readout Filter Topology
open scoped FixedMass InnerProductSpace ComplexConjugate
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 530000

variable {A B : Readout.Hamiltonian} {P R S : UnitTorusOperator}
  {t C L : ℝ} {f k : UnitTorusL2}
variable {M H : Readout.Hamiltonian} {χ : Cut} {a K U : ℝ}

theorem incoming_local (r : Zone M P t C) (ht : 0 < t) (hc : 0 ≤ C)
    (hp : ‖P‖ ≤ 1) (hs : P.adjoint = P)
    (hf : ∀ u, P (r.cut u) = (r.cut u:UnitTorusL2))
    (u : UnitTorusDomain) (hu : ‖P u‖ ≤ U) (hv : t*‖P (M u)‖ ≤ U) :
    energy M t (r.cut u) ≤ (1+C)*U^2 := by
  have he : ⟪M u,(r.cut (r.cut u):UnitTorusL2)⟫_ℂ =
      ⟪P (M u),(r.cut (r.cut u):UnitTorusL2)⟫_ℂ := by
    rw [← ContinuousLinearMap.adjoint_inner_right,hs,hf]
  have h₁ : ‖(r.cut (r.cut u):UnitTorusL2)‖ ≤ U :=
    (r.bound _).trans (((P.le_opNorm _).trans
      (mul_le_of_le_one_left (norm_nonneg _) hp)).trans ((r.bound _).trans hu))
  have h := r.ims u
  rw [he] at h
  refine h.trans ?_
  rw [add_mul,one_mul,sq U]
  refine add_le_add ?_ (mul_le_mul_of_nonneg_left
    ((pow_le_pow_left₀ (norm_nonneg _) hu 2).trans_eq (sq _)) hc)
  refine (mul_le_mul_of_nonneg_left ((Complex.re_le_norm _).trans (norm_inner_le_norm _ _))
    ht.le).trans ?_
  rw [← mul_assoc]
  exact mul_le_mul hv h₁ (norm_nonneg _) ((norm_nonneg _).trans hu)

theorem forcing_local (r : Zone M P t C) (d : Zone A P t C)
    (h : Agreement d M H χ a K) (he : ∀ u, diag H u = energy M t u)
    (hd : d.cut = r.cut) (ht : 0 < t) (hc : 0 ≤ C) (hk : 0 ≤ K)
    (ha : 0 ≤ a) (hb : t*a ≤ 1) (hp : ‖P‖ ≤ 1) (hs : P.adjoint = P)
    (hf : ∀ u, P (r.cut u) = (r.cut u:UnitTorusL2))
    (hi : ∀ z : UnitTorusDomain, P ((z:UnitTorusL2)-χ z) = (z:UnitTorusL2)-χ z)
    (u : UnitTorusDomain) (hu : ‖P u‖ ≤ U) (hv : t*‖P (M u)‖ ≤ U) :
    d.Source (M u-A (χ u)) (Collar.charge C K U) := by
  have hU := (norm_nonneg _).trans hu
  have h₁ : Real.sqrt (diag H (d.cut u)) ≤ Real.sqrt (1+C)*U := by
    rw [hd,he]
    refine (Real.sqrt_le_sqrt (incoming_local r ht hc hp hs hf u hu hv)).trans_eq ?_
    rw [Real.sqrt_mul (by positivity),Real.sqrt_sq hU]
  refine local_source h hs hi ht ha hb hk u ?_
  refine (add_le_add (mul_le_mul_of_nonneg_left h₁ (by positivity : 0 ≤ 2*K))
    (add_le_add hv hu)).trans_eq ?_
  unfold Collar.charge
  ring

end Critical.Collar.Node
