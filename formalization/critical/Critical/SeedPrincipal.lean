import Critical.RecordField
import Critical.GapStart

/-!
§4. The microscopic kinetic bound follows from the actual ten entries
of the recorded matrix. We use the same generator in the comparison
and in the Fourier representation of the potential.
-/
noncomputable section
namespace Critical.Seed
open PAM4D FixedMass Modes
open scoped FixedMass InnerProductSpace
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 480000

def free : Kinetic := matrixKinetic 1 (by
  intro i j
  rw [sub_self,abs_zero]
  norm_num)

theorem free_eq : free.D = bareDomainOperator 1 := by
  ext u : 1
  apply (torusOperatorFourierBasis 1).repr.injective
  ext k
  rw [free,matrixKinetic_repr,bareDomainOperator_repr,matrixSymbol_one]

def Principal (d : Kinetic) : Prop :=
  ∀ u : UnitTorusDomain, 3/4*(⟪bareDomainOperator 1 u,(u:UnitTorusL2)⟫_ℂ).re ≤
    (⟪d.D u,(u:UnitTorusL2)⟫_ℂ).re

theorem free_principal : Principal free := by
  intro u
  rw [free_eq]
  linarith only [Screen.bare_nonneg u]

private theorem diagonal_sum {u v : UnitTorusL2} {b : Grid 4 → ℝ}
    (hv : ∀ k, (torusOperatorFourierBasis 1).repr v k =
      (b k : ℂ) * (torusOperatorFourierBasis 1).repr u k) :
    HasSum (fun k : Grid 4 => b k * ‖(torusOperatorFourierBasis 1).repr u k‖^2)
      (⟪v,u⟫_ℂ).re := by
  let e := (torusOperatorFourierBasis 1).repr
  have hh : HasSum (fun k : Grid 4 => ⟪e v k,e u k⟫_ℂ)
      ⟪e v,e u⟫_ℂ := lp.hasSum_inner _ _
  rw [← e.inner_map_map v u]
  apply (hh.mapL Complex.reCLM).congr_fun
  intro k
  change _ = (⟪e v k,e u k⟫_ℂ).re
  rw [show e v k = (b k : ℂ) • e u k from hv k,inner_smul_left,Complex.conj_ofReal,
    Complex.re_ofReal_mul]
  exact congrArg (_ * ·) (norm_sq_eq_re_inner (𝕜 := ℂ) (e u k))

theorem recorded_principal {N L : ℝ} (p : Record.Point N L) (hp : matrixCube p.G (1/16)) :
    Principal p.kinetic := by
  intro u
  have hc := diagonal_sum (u := (u : UnitTorusL2)) (b := massiveFrequency 1)
    (bareDomainOperator_repr (1:ℝ) u)
  have he := diagonal_sum (u := (u : UnitTorusL2)) (b := matrixSymbol p.G)
    (matrixKinetic_repr (matrixCube_of_upper p.symm p.cube) u)
  refine hasSum_le (fun k => ?_) (hc.mul_left (3/4)) he
  rw [← mul_assoc]
  have hw : massiveFrequency 1 k = 1+frequency k := rfl
  exact mul_le_mul_of_nonneg_right
    (by linarith only [hw,(abs_le.mp (hp.bound (by norm_num) k)).1]) (sq_nonneg _)

end Critical.Seed
