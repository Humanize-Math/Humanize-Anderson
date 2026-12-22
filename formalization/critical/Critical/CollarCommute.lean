import Critical.CollarPositive

/-! On a common collar the commutator is supported in both slots.
This estimate uses the positive form itself, never a microscopic
bound on the gradient of a reference solution. -/
noncomputable section
namespace Critical.Collar
open PAM4D FixedMass MeasureTheory Modes Readout Filter Topology
open scoped FixedMass InnerProductSpace ComplexConjugate
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 410000

variable {A B : Readout.Hamiltonian} {P R S : UnitTorusOperator}
  {t C L : ℝ} {f k : UnitTorusL2}
abbrev Cut := UnitTorusDomain → UnitTorusDomain
variable {χ : Cut} {H : Readout.Hamiltonian} {u z : UnitTorusDomain}

def comm (H : Readout.Hamiltonian) (χ : Cut) (u z : UnitTorusDomain) :=
  ⟪H u,(χ z:UnitTorusL2)⟫_ℂ - ⟪H (χ u),(z:UnitTorusL2)⟫_ℂ

theorem flip_comm (h : Positive H) (χ : Cut) (u z : UnitTorusDomain) :
    comm H χ u z = -conj (comm H χ z u) := by
  rw [comm,comm,map_sub,inner_conj_symm,inner_conj_symm,neg_sub,h.symm u,h.symm (χ u)]

def EnergyCut (H : Readout.Hamiltonian) (χ : Cut) (C : ℝ) :=
  ∀ v, Real.sqrt (diag H (χ v)) ≤ C*Real.sqrt (diag H v)

theorem comm_norm (h : Positive H) (hc : EnergyCut H χ C) (u z : UnitTorusDomain) :
    ‖comm H χ u z‖ ≤ 2*C*Real.sqrt (diag H u)*Real.sqrt (diag H z) := by
  refine (norm_sub_le _ _).trans ((add_le_add
    ((h.schwarz u (χ z)).trans (mul_le_mul_of_nonneg_left (hc z) (Real.sqrt_nonneg _)))
    ((h.schwarz (χ u) z).trans (mul_le_mul_of_nonneg_right (hc u) (Real.sqrt_nonneg _)))).trans_eq ?_)
  ring

structure Strip (d : Zone A P t C) (H : Readout.Hamiltonian) (χ : Cut) (K : ℝ) : Prop where
  positive : Positive H
  multiplier : EnergyCut H χ K
  support : ∀ u z, comm H χ u z = comm H χ u (d.cut z)
  compare : ∀ z, diag H (d.cut z) ≤ energy A t (d.cut z) + ‖P z‖^2

namespace Strip
variable {d : Zone A P t C} {K : ℝ} (s : Strip d H χ K)
include s

theorem localize (u z : UnitTorusDomain) :
    comm H χ u z = comm H χ (d.cut u) (d.cut z) := by
  rw [s.support u z,flip_comm s.positive χ u,s.support (d.cut z) u,
    flip_comm s.positive χ (d.cut u) (d.cut z)]

theorem test (z : UnitTorusDomain) : Real.sqrt (diag H (d.cut z)) ≤ d.X z := by
  unfold Zone.X
  refine (Real.sqrt_le_sqrt (s.compare z)).trans ?_
  refine Real.sqrt_le_iff.mpr ⟨by positivity,?_⟩
  rcases le_total 0 (energy A t (d.cut z)) with hp|hp
  · nlinarith only [Real.sq_sqrt hp,
      mul_nonneg (Real.sqrt_nonneg (energy A t (d.cut z))) (norm_nonneg (P z))]
  · rw [Real.sqrt_eq_zero_of_nonpos hp,zero_add]
    exact add_le_of_nonpos_left hp

theorem estimate (hk : 0 ≤ K) (u z : UnitTorusDomain) :
    ‖comm H χ u z‖ ≤ 2*K*Real.sqrt (diag H (d.cut u))*d.X z := by
  rw [s.localize u z]
  exact (comm_norm s.positive s.multiplier _ _).trans
    (mul_le_mul_of_nonneg_left (s.test z) (by positivity))

end Strip
end Critical.Collar
