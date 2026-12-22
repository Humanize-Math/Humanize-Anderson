import PaperAlignment.ShapeChordSquare

/-! A linear moving multiplier and a linear mass produce an actual
cubic observation. The Green propagator is fixed on the segment. -/
noncomputable section
namespace Critical.Shield.Method.Vary.ShapeGauges.Six
open Filter MeasureTheory Set PAM4D FixedMass Modes
open scoped Topology ContDiff ComplexConjugate
set_option maxHeartbeats 600000

open scoped FixedMass InnerProductSpace
local instance chordPolyValueOne : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
local notation "Op" => UnitTorusOperator
local notation "H" => UnitTorusL2
variable (A B : Op) (e f u v : H) (g c a r : ℝ)

def coefficients : Fin 4 → ℂ :=
  let α := ⟪e,A f⟫_ℂ
  let β := ⟪e,B f⟫_ℂ
  let p := A u
  let q := A v+B u
  let s := B v
  ![g*α-(c-1)+(g:ℂ)^2*⟪e,p⟫_ℂ - 2*g*(c-1)*r*α+(g:ℂ)^3*⟪u,p⟫_ℂ,
    g*β-a+(g:ℂ)^2*⟪e,q⟫_ℂ - 2*g*r*((c-1)*β+a*α)+(g:ℂ)^3*(⟪u,q⟫_ℂ+⟪v,p⟫_ℂ),
    (g:ℂ)^2*⟪e,s⟫_ℂ-2*g*r*a*β+(g:ℂ)^3*(⟪u,s⟫_ℂ+⟪v,q⟫_ℂ),
    (g:ℂ)^3*⟪v,s⟫_ℂ]

set_option maxHeartbeats 1300000 in
theorem cubic_expansion (t : ℝ) :
    let M := A+(t:ℂ) • B
    let x := u+(t:ℂ) • v
    let p := c+t*a
    (g:ℂ)*⟪e,M f⟫_ℂ - ((p-1:ℝ):ℂ) + ((g^2:ℝ):ℂ)*⟪e,M x⟫_ℂ -
      ((2*g*(p-1)*r:ℝ):ℂ)*⟪e,M f⟫_ℂ + ((g*g^2:ℝ):ℂ)*⟪x,M x⟫_ℂ =
    eval (coefficients A B e f u v g c a r) t := by
  intro M x p
  rw [eval_explicit]
  simp [-Complex.coe_smul,M,x,p,coefficients,map_add,map_smul,inner_add_left,inner_add_right,
    inner_smul_left,inner_smul_right]
  ring

end Critical.Shield.Method.Vary.ShapeGauges.Six
end