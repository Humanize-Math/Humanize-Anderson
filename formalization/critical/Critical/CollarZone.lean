import Critical.AverageInverse

/-! §5. Local energy and Caccioppoli for the two signs of the scalar
damping. We normalize only the form. R is the physical inverse. -/
noncomputable section
namespace Critical.Collar
open PAM4D FixedMass MeasureTheory Modes Readout Filter Topology
open scoped FixedMass InnerProductSpace ComplexConjugate
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 410000

variable {A B : Readout.Hamiltonian} {P R S : UnitTorusOperator}
  {t C L : ℝ} {f k : UnitTorusL2}

def energy (A : Readout.Hamiltonian) (t : ℝ) (u : UnitTorusDomain) :=
  t*(⟪A u,(u:UnitTorusL2)⟫_ℂ).re + 3*‖(u:UnitTorusL2)‖^2

/-- An IMS error at a cutoff in the plateau of the displacement. -/
structure Zone (A : Readout.Hamiltonian) (P : UnitTorusOperator) (t C : ℝ) where
  cut : UnitTorusDomain → UnitTorusDomain
  bound : ∀ u, ‖(cut u:UnitTorusL2)‖ ≤ ‖P u‖
  twice : ∀ u, ‖P (cut (cut u))‖ ≤ ‖P u‖
  ims : ∀ u, energy A t (cut u) ≤
    t*(⟪A u,(cut (cut u):UnitTorusL2)⟫_ℂ).re + C*‖P u‖^2

namespace Zone

def X (d : Zone A P t C) (u : UnitTorusDomain) :=
  Real.sqrt (energy A t (d.cut u)) + ‖P u‖

def Source (d : Zone A P t C) (f : UnitTorusL2) (L : ℝ) :=
  ∀ u : UnitTorusDomain,
    t*‖⟪f,(u:UnitTorusL2)⟫_ℂ‖ ≤ L*d.X u ∧
    t*‖⟪f,(d.cut (d.cut u):UnitTorusL2)⟫_ℂ‖ ≤ L*d.X u

theorem le_X (d : Zone A P t C) (u : UnitTorusDomain) : ‖P u‖ ≤ d.X u :=
  le_add_of_nonneg_left (Real.sqrt_nonneg _)

theorem direct (d : Zone A P t C) (ht : 0 < t) (v : UnitTorusL2) :
    d.Source (P.adjoint v) (t*‖v‖) := by
  intro u
  rw [ContinuousLinearMap.adjoint_inner_left,ContinuousLinearMap.adjoint_inner_left,mul_assoc]
  constructor
  · exact mul_le_mul_of_nonneg_left ((norm_inner_le_norm _ _).trans
      (mul_le_mul_of_nonneg_left (d.le_X u) (norm_nonneg _))) ht.le
  · exact mul_le_mul_of_nonneg_left ((norm_inner_le_norm _ _).trans
      (mul_le_mul_of_nonneg_left ((d.twice u).trans (d.le_X u)) (norm_nonneg _))) ht.le

private theorem close {x y : ℝ} (hy : 0 ≤ y) (hc : 0 ≤ C) (hl : 0 ≤ L)
    (hx : x^2 ≤ L*(x+y) + C*y^2) :
    x+y ≤ 2*L+(C+3)*y := by
  by_contra! h
  have ha : L + (C+2)*y < x := by linarith
  have hb : L + 2*y < x := by nlinarith only [ha,mul_nonneg hc hy]
  have he := mul_lt_mul_of_pos_right ha (by linarith : 0 < x)
  nlinarith only [hx,he,mul_le_mul_of_nonneg_left (show y ≤ x by linarith) (mul_nonneg hc hy),
    mul_le_mul_of_nonneg_left (show L ≤ 2*x by linarith) hy]

theorem estimate (d : Zone A P t C) (ht : 0 < t) (hc : 0 ≤ C)
    (hl : 0 ≤ L) (hf : d.Source f L) {u : UnitTorusDomain} (hu : A u = f) :
    d.X u ≤ 2*L+(C+3)*‖P u‖ := by
  apply close (norm_nonneg _) hc hl
  have h := d.ims u
  rw [hu] at h
  have hh := (mul_le_mul_of_nonneg_left (Complex.re_le_norm _) ht.le).trans (hf u).2
  rcases le_total 0 (energy A t (d.cut u)) with hp|hp
  · rw [Real.sq_sqrt hp]
    exact h.trans (add_le_add hh le_rfl)
  · rw [Real.sqrt_eq_zero_of_nonpos hp,zero_pow (by decide : 2 ≠ 0)]
    positivity

end Zone
end Critical.Collar
