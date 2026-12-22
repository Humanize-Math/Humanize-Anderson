import Critical.TransitArcCellWide
import Critical.TransitArcCellRapid
import Critical.SeedPrincipal

noncomputable section
namespace Critical.LinearFlow.Meter
open Set MeasureTheory Filter Topology PAM4D FixedMass Readout Modes Decay
open scoped FixedMass InnerProductSpace ComplexConjugate
local instance arcCellBlendInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 560000

local notation "Op" => UnitTorusOperator
local notation "E₀" => UnitTorusL2
variable {Ω : Type} [MeasurableSpace Ω] {d : Modes.Sample Ω} {z : Ω}
  {a x : Coordinates.Kinetic} {s t M δ w κ : ℝ}

open Trajectory.FirstContact.Outer.Residual


variable {G G' : KineticMatrix}

variable {e : Modes.Sample Ω} {r h J C B : ℝ}
local instance arcCellMixSep : TopologicalSpace.SeparableSpace UnitTorusL2 :=
  separableSpace_unitTorusL2


def blend (G G' : KineticMatrix) (r : ℝ) := G + r • (G'-G)

theorem blend_cube (hG : matrixCube G (1/32))
    (hf : ∀ i j, |r| * |G' i j-G i j| ≤ 2) (hh : 0 < h) (hh' : h ≤ 1/64) :
    matrixCube (blend G G' (h*r)) (1/16) := by
  intro i j
  simp only [blend,Matrix.add_apply,Matrix.smul_apply,Matrix.sub_apply,smul_eq_mul]
  rw [add_sub_right_comm]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul,abs_mul,abs_of_pos hh,mul_assoc]
  linarith only [hG i j,mul_le_mul_of_nonneg_left (hf i j) hh.le,hh']

theorem blend_symbol (G G' : KineticMatrix) (r : ℝ) (k : Grid 4) :
    matrixSymbol (blend G G' r) k = matrixSymbol G k +
      r*(matrixSymbol G' k-matrixSymbol G k) := by
  simp only [matrixSymbol,matrixForm,blend,Matrix.add_apply,Matrix.smul_apply,Matrix.sub_apply,
    smul_eq_mul,add_sub_add_left_eq_sub,add_assoc,← Finset.sum_sub_distrib,
    Finset.mul_sum,← Finset.sum_add_distrib]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  ring

def combined (d e : Modes.Sample Ω) (r : ℝ) (hG : matrixCube (blend G G' r) (1/8)) :
    Modes.Sample Ω where
  ref := matrixKinetic _ hG
  V z := d.V z + (r:ℂ) • (e.V z-d.V z)
  meas u := (d.meas u).add (((continuous_const (y := (r:ℂ))).smul
    (continuous_id (X := E₀))).measurable.comp ((e.meas u).sub (d.meas u)))
  symm z u v := by
    simp only [ContinuousLinearMap.add_apply,ContinuousLinearMap.smul_apply,
      ContinuousLinearMap.sub_apply,inner_add_left,inner_add_right,inner_smul_left,
      inner_smul_right,inner_sub_left,inner_sub_right,Complex.conj_ofReal,d.symm,e.symm]

theorem blend_kinetic (hG : matrixCube G (1/8)) (hH : matrixCube G' (1/8))
    (hp : matrixCube (blend G G' r) (1/8)) (u : UnitTorusDomain) :
    (matrixKinetic _ hp).D u = (matrixKinetic _ hG).D u +
      (r:ℂ) • ((matrixKinetic _ hH).D u - (matrixKinetic _ hG).D u) := by
  apply (torusOperatorFourierBasis 1).repr.injective
  ext k
  rw [map_add,map_smul,map_sub,lp.coeFn_add,Pi.add_apply,lp.coeFn_smul,Pi.smul_apply,
    lp.coeFn_sub,Pi.sub_apply,matrixKinetic_repr,matrixKinetic_repr,matrixKinetic_repr,
    blend_symbol,smul_eq_mul,Complex.ofReal_add,Complex.ofReal_mul,Complex.ofReal_sub]
  ring

private theorem combine_eq {F : Type*} [AddCommGroup F] [Module ℂ F]
    (x y z u v : F) (c : ℂ) :
    x + c • (u-x) + (y + c • (v-y)) + z =
    x+y+z+c • (u+v+z-(x+y+z)) := by
  simp only [smul_add,smul_sub]
  abel

theorem combined_apply (hG : matrixCube G (1/8)) (hH : matrixCube G' (1/8))
    (hd : d.ref.D = (matrixKinetic _ hG).D) (he : e.ref.D = (matrixKinetic _ hH).D)
    (hp : matrixCube (blend G G' r) (1/8)) (z : Ω) (u : UnitTorusDomain) (M : Op) :
    addBounded ((combined d e r hp).A z) M u =
      addBounded (d.A z) M u + (r:ℂ) • (addBounded (e.A z) M u - addBounded (d.A z) M u) := by
  change (matrixKinetic _ hp).D u + (d.V z (u:E₀) +
    (r:ℂ) • (e.V z (u:E₀)-d.V z (u:E₀))) + M (u:E₀) =
    d.ref.D u + d.V z (u:E₀) + M (u:E₀) +
      (r:ℂ) • (e.ref.D u + e.V z (u:E₀) + M (u:E₀) - (d.ref.D u + d.V z (u:E₀) + M (u:E₀)))
  rw [hd,he,blend_kinetic hG hH hp]
  exact combine_eq _ _ _ _ _ _

end Critical.LinearFlow.Meter
