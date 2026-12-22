import Critical.CollarPair

/-! A bounded nonlocal part of the node operator is retained on
both sides of the comparison. Scalar absorption controls the norm
of the solution of each local source problem. -/
noncomputable section
namespace Critical.Collar.Node
open PAM4D FixedMass MeasureTheory Modes Readout Filter Topology
open scoped FixedMass InnerProductSpace ComplexConjugate
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 530000

variable {A B : Readout.Hamiltonian} {P R S : UnitTorusOperator}
  {t C L : ℝ} {f k : UnitTorusL2}
variable {X Y U V H D σ : ℝ}

private theorem four (ht : 0 < t) (hs : 0 < σ)
    (hx : t*σ*X^2 ≤ D) (hy : t*σ*Y^2 ≤ D) (hu : t*σ*U^2 ≤ D) :
    t*σ*((X+U)*(Y+U)) ≤ 4*D := by
  have he : (X+U)*(Y+U) ≤ X^2+Y^2+2*U^2 := by
    nlinarith only [sq_nonneg (X-Y),sq_nonneg (X-U),sq_nonneg (Y-U)]
  refine (mul_le_mul_of_nonneg_left he (mul_pos ht hs).le).trans ?_
  linarith only [hx,hy,hu]

theorem balance (ht : 0 < t) (hs : 0 < σ) (hh : 1 ≤ H) (hw : V ≤ H*σ)
    (hu : 0 ≤ U) (hv : 0 ≤ V) (hx : 0 ≤ X) (hy : 0 ≤ Y)
    (h₁ : t*σ*X^2 ≤ D) (h₂ : t*σ*Y^2 ≤ D) (h₃ : t*σ*U^2 ≤ D) :
    t * (V*U*X + (V*U + X*V)*(H*(Y+U))) ≤ 8*H^2*D := by
  have hH := zero_le_one.trans hh
  have h₀ : V*U*X ≤ (V*U+X*V)*(H*(Y+U)) := by
    rw [show V*U*X = X*V*U by ring]
    exact mul_le_mul (le_add_of_nonneg_left (by positivity))
      ((le_add_of_nonneg_left hy).trans (le_mul_of_one_le_left (by positivity) hh))
      hu (by positivity)
  calc
    _ ≤ t*(2*((V*U+X*V)*(H*(Y+U)))) :=
      mul_le_mul_of_nonneg_left (by linarith only [h₀]) ht.le
    _ = V*(2*t*H*((X+U)*(Y+U))) := by ring
    _ ≤ H*σ*(2*t*H*((X+U)*(Y+U))) :=
      mul_le_mul_of_nonneg_right hw (by positivity)
    _ = 2*H^2 * (t*σ*((X+U)*(Y+U))) := by ring
    _ ≤ 2*H^2 * (4*D) :=
      mul_le_mul_of_nonneg_left (four ht hs h₁ h₂ h₃) (by positivity)
    _ = _ := by ring

end Critical.Collar.Node
