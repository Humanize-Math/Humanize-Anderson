import Critical.ClockProfileBowl
import Critical.PivotReadings
import Critical.StripBody

/-! The ten Fourier differences on the unit torus give a real
linear map. In particular a scalar mass has no kinetic component,
and every symmetric quadratic insertion is recovered exactly. -/
noncomputable section
namespace Critical.Tangent.Match
open PAM4D FixedMass Modes Lifts TwoLoop.Physical
set_option maxHeartbeats 320000

def indices : Record.Upper ≃ Fin 10 :=
  Fintype.equivFinOfCardEq (by decide : Fintype.card Record.Upper = 10)

def project : (Grid 4 → ℝ) →ₗ[ℝ] MatrixData where
  toFun f i := matrix f (indices.symm i).1.1 (indices.symm i).1.2
  map_add' f g := by
    funext i
    simp only [matrix,Matrix.of_apply,Critical.Coordinates.extract,diff,Pi.add_apply]
    split <;> ring
  map_smul' c f := by
    funext i
    simp only [matrix,Matrix.of_apply,Critical.Coordinates.extract,diff,Pi.smul_apply,
      RingHom.id_apply,smul_eq_mul]
    split <;> ring

theorem scalar_zero (a : ℝ) : project (fun _ => a) = 0 := by
  funext i
  simp only [project,LinearMap.coe_mk,AddHom.coe_mk,matrix,Matrix.of_apply,
    Critical.Coordinates.extract,diff,Pi.zero_apply]
  split <;> ring

def tensor (H : MatrixData) : KineticMatrix :=
  Matrix.of fun i j => H (Trajectory.Body.index i j)

theorem tensor_symm (H : MatrixData) (i j) : tensor H i j = tensor H j i := by
  apply congrArg H
  unfold Trajectory.Body.index
  apply congrArg
  exact Subtype.ext (Prod.ext (min_comm _ _) (max_comm _ _))

theorem exact_quadratic (H : MatrixData) : project (bowl (tensor H)) = H := by
  funext i
  let a := indices.symm i
  change matrix (bowl (tensor H)) a.1.1 a.1.2 = H i
  rw [bowl_matrix (tensor_symm _)]
  apply congrArg H
  have he : Trajectory.Body.index a.1.1 a.1.2 = indices a := by
    unfold Trajectory.Body.index
    simp only [min_eq_left a.2,max_eq_right a.2]
    rfl
  exact he.trans (indices.apply_symm_apply _)

theorem mass_quadratic (H : MatrixData) (a : ℝ) :
    project (fun k => a + bowl (tensor H) k) = H := by
  change project ((fun _ => a) + bowl (tensor H)) = _
  rw [map_add,scalar_zero,zero_add,exact_quadratic]

end Critical.Tangent.Match
