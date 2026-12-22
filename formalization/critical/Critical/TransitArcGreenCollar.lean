import Critical.CollarLayout

noncomputable section
namespace Critical.Collar
open PAM4D FixedMass MeasureTheory Modes Readout Filter Topology
open scoped FixedMass InnerProductSpace ComplexConjugate
local instance arcGreenCollarFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 370000

variable {A B : Readout.Hamiltonian} {P R S : UnitTorusOperator}
  {t C L K : ℝ} {f k : UnitTorusL2}
  {u v : UnitTorusDomain}

private theorem localized_sqrt {a x y : ℝ} (hc : 0 ≤ C) (hx : 0 ≤ x) (hy : 0 ≤ y)
    (ha : a ≤ x*y+C*y^2) :
    Real.sqrt a ≤ x+(C+1)*y := by
  apply Real.sqrt_le_iff.mpr
  refine ⟨by positivity,ha.trans ?_⟩
  nlinarith only [sq_nonneg x,sq_nonneg (C*y),sq_nonneg y,
    mul_nonneg hx hy,mul_nonneg hc (sq_nonneg y),mul_nonneg hc (mul_nonneg hx hy)]

/-- A spatial L2 bound on the solution suffices, with a global L2 bound
on the source, which can include the long range correction. -/
theorem Zone.localized_energy (d : Zone A P t C) (ht : 0 < t)
    (hc : 0 ≤ C) (hp : ‖P‖ ≤ 1) (u : UnitTorusDomain) :
    Real.sqrt (diag (boost A t) (d.cut u)) ≤
      t*‖A u‖+(C+1)*‖P u‖ := by
  rw [boost_diag]
  refine localized_sqrt hc (by positivity) (norm_nonneg _) ((d.ims u).trans ?_)
  rw [mul_assoc]
  refine add_le_add (mul_le_mul_of_nonneg_left ((Complex.re_le_norm _).trans
    ((norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)))) ht.le) le_rfl
  exact (d.bound (d.cut u)).trans (((ContinuousLinearMap.le_of_opNorm_le P hp _).trans_eq
    (one_mul _)).trans (d.bound u))

namespace Geometry
variable (d : Geometry A P t C K)

theorem shared_energy (ht : 0 < t) (hc : 0 ≤ C) (hp : ‖P‖ ≤ 1)
    (ha : ∀ u v : UnitTorusDomain, ⟪A u,(v:UnitTorusL2)⟫_ℂ = ⟪(u:UnitTorusL2),A v⟫_ℂ)
    (hb : ∀ u v : UnitTorusDomain, ⟪B u,(v:UnitTorusL2)⟫_ℂ = ⟪(u:UnitTorusL2),B v⟫_ℂ)
    (he : d.Same B) (v : UnitTorusDomain) :
    Real.sqrt (diag (boost A t) (d.zone.cut v)) ≤ t*‖B v‖+(C+1)*‖P v‖ := by
  have hh : d.zone.Consistent B := by
    intro w
    rw [he.1,hb w,ha w,he.1]
  have h := (d.zone.change hh).localized_energy ht hc hp v
  change Real.sqrt (diag (boost B t) (d.zone.cut v)) ≤ _ at h
  rw [boost_diag,energy,he.1] at h
  rw [boost_diag,energy]
  exact h

theorem shared_comm (ht : 0 < t) (hc : 0 ≤ C) (hp : ‖P‖ ≤ 1) (hk : 0 ≤ K)
    (ha : ∀ u v : UnitTorusDomain, ⟪A u,(v:UnitTorusL2)⟫_ℂ = ⟪(u:UnitTorusL2),A v⟫_ℂ)
    (hb : ∀ u v : UnitTorusDomain, ⟪B u,(v:UnitTorusL2)⟫_ℂ = ⟪(u:UnitTorusL2),B v⟫_ℂ)
    (hg : Positive (boost A t)) (he : d.Same B) (u v : UnitTorusDomain) :
    ‖comm (boost A t) d.ext u v‖ ≤
      2*K*(t*‖A u‖+(C+1)*‖P u‖)*(t*‖B v‖+(C+1)*‖P v‖) := by
  have hs : Strip d.zone (boost A t) d.ext K :=
    ⟨hg,d.multiplier,d.support,fun _ => (boost_diag _ _ _).le.trans
      (le_add_of_nonneg_right (sq_nonneg _))⟩
  rw [hs.localize]
  exact (comm_norm hg d.multiplier _ _).trans (mul_le_mul
    (mul_le_mul_of_nonneg_left (d.zone.localized_energy ht hc hp u) (by positivity))
    (d.shared_energy ht hc hp ha hb he v) (Real.sqrt_nonneg _) (by positivity))

end Geometry
end Critical.Collar
