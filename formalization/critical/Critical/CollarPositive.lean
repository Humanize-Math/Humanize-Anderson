import Critical.CollarZone

/-! Cauchy–Schwarz for the positive shifted form on the common
operator domain. No completeness in the form norm is required. -/
noncomputable section
namespace Critical.Collar
open PAM4D FixedMass MeasureTheory Modes Readout Filter Topology
open scoped FixedMass InnerProductSpace ComplexConjugate
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 410000

variable {A B : Readout.Hamiltonian} {P R S : UnitTorusOperator}
  {t C L : ℝ} {f k : UnitTorusL2}

def diag (A : Readout.Hamiltonian) (u : UnitTorusDomain) :=
  (⟪A u,(u:UnitTorusL2)⟫_ℂ).re

structure Positive (A : Readout.Hamiltonian) : Prop where
  symm : ∀ u v : UnitTorusDomain, ⟪A u,(v:UnitTorusL2)⟫_ℂ = ⟪(u:UnitTorusL2),A v⟫_ℂ
  lower : ∀ u : UnitTorusDomain, ‖(u:UnitTorusL2)‖^2 ≤ diag A u

theorem Positive.nonneg (h : Positive A) (u : UnitTorusDomain) : 0 ≤ diag A u :=
  (sq_nonneg _).trans (h.lower u)

theorem Positive.schwarz (h : Positive A) (u v : UnitTorusDomain) :
    ‖⟪A u,(v:UnitTorusL2)⟫_ℂ‖ ≤ Real.sqrt (diag A u)*Real.sqrt (diag A v) := by
  letI : PreInnerProductSpace.Core ℂ (↥UnitTorusDomain) := {
    inner := fun x y => ⟪A x,(y:UnitTorusL2)⟫_ℂ
    conj_inner_symm := fun x y => (inner_conj_symm _ _).trans (h.symm x y).symm
    re_inner_nonneg := h.nonneg
    add_left := fun x y z => by rw [map_add,inner_add_left]
    smul_left := fun x y r => by rw [map_smul,inner_smul_left] }
  have he : ‖⟪A u,(v:UnitTorusL2)⟫_ℂ‖ * ‖⟪A v,(u:UnitTorusL2)⟫_ℂ‖ ≤ diag A u * diag A v :=
    InnerProductSpace.Core.inner_mul_inner_self_le (𝕜 := ℂ) u v
  have hh : ‖⟪A v,(u:UnitTorusL2)⟫_ℂ‖ = ‖⟪A u,(v:UnitTorusL2)⟫_ℂ‖ := by
    rw [h.symm v u,norm_inner_symm]
  rw [hh,← sq] at he
  rwa [← Real.sqrt_mul (h.nonneg _),Real.le_sqrt (norm_nonneg _)
    (mul_nonneg (h.nonneg _) (h.nonneg _))]

/-- Complete a cutoff to a square partition to pay the multiplication
cost using the coercivity of the *whole* form. -/
theorem Positive.cut (h : Positive A) {u v w : UnitTorusDomain}
    (hc : 0 ≤ C) (hi : diag A v + diag A w ≤ diag A u + C*‖(u:UnitTorusL2)‖^2) :
    Real.sqrt (diag A v) ≤ Real.sqrt (1+C)*Real.sqrt (diag A u) := by
  rw [← Real.sqrt_mul (by positivity),add_mul,one_mul]
  exact Real.sqrt_le_sqrt (((le_add_of_nonneg_right (h.nonneg w)).trans hi).trans
    (add_le_add le_rfl (mul_le_mul_of_nonneg_left (h.lower u) hc)))

end Critical.Collar
