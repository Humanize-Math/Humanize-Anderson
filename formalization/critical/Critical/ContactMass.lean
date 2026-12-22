import Critical.ContactProfile
import Critical.NodeBudget

/-! Conversion of the physical paired estimate to the normalized
weight of the first contact cell. The phase -i disappears in the
local squared norm, and both legs pay the same normalization. -/
noncomputable section
namespace Critical.Trajectory.FirstContact
open PAM4D FixedMass MeasureTheory Modes Readout Filter Topology
open scoped FixedMass InnerProductSpace ComplexConjugate
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 420000

open ExtraLift TraceOverlap
variable {E : Set UnitTorus} {t v g : ℝ} {D : UnitTorusOperator}

private theorem mass_scale (E : Set UnitTorus) (z : ℂ) (u : UnitTorusL2) :
    mass E (z • u) = ‖z‖^2 * mass E u := by
  rw [mass,mass,← integral_const_mul]
  refine integral_congr_ae ?_
  filter_upwards [ae_restrict_of_ae (s := E) (Lp.coeFn_smul z u)] with x he
  rw [he,Pi.smul_apply,norm_smul,mul_pow]

private theorem bare (E : Set UnitTorus) (f : UnitTorusL2) (R : UnitTorusOperator)
    (v : ℝ) :
    localSq E f (perturb D g) R v = localSq E f (Cell.damping D g) R v := by
  have hw : perturb D g = (-Complex.I) • Cell.damping D g := by
    rw [perturb,absorbHeat,Cell.damping,smul_smul,neg_mul]
  rw [localSq,localSq,hw,ContinuousLinearMap.smul_apply,mass_scale,norm_neg,
    Complex.norm_I,one_pow,one_mul]

def probeCost (f : UnitTorusL2) := (max 1 ‖f‖)^2

theorem normalized (E : Set UnitTorus) (f : UnitTorusL2) (R : UnitTorusOperator)
    (v g : ℝ) (D : UnitTorusOperator) :
    Collar.Node.normCost (perturb D g) R f E 1 v =
      probeCost f * localSq E (Cell.probe f) (Cell.damping D g) R v := by
  have hp : 0 < max 1 ‖f‖ := zero_lt_one.trans_le (le_max_left _ _)
  have he : f = ((max 1 ‖f‖:ℝ):ℂ) • Cell.probe f := by
    rw [Cell.probe,Complex.coe_smul,smul_inv_smul₀ hp.ne']
  simp only [Collar.Node.normCost,Collar.Node.reduced,one_pow,Complex.ofReal_one,
    inv_one,one_smul,bare]
  conv_lhs => rw [he]
  simp only [localSq,map_smul,mass_scale,Complex.norm_real,Real.norm_of_nonneg hp.le,
    probeCost]
  ring

def normalize_collar (E : Set UnitTorus) (f : UnitTorusL2) (R : UnitTorusOperator)
    (v g : ℝ) (D : UnitTorusOperator) {J : ℝ → ℝ} {h F : ℝ}
    (b : ExtraLift.Collar J t h (Collar.Node.normCost (perturb D g) R f E 1 v) F) :
    ExtraLift.Collar J t h (localSq E (Cell.probe f) (Cell.damping D g) R v)
      (probeCost f * F) := by
  have hn : 0 ≤ probeCost f := sq_nonneg _
  refine { b with
    c := probeCost f*b.c
    positive := mul_nonneg hn b.positive
    pair := ?_
    scale := ?_ }
  · filter_upwards [b.pair] with x hx
    rwa [mul_comm (probeCost f),mul_assoc b.c (probeCost f),← normalized]
  · rw [mul_left_comm 2, mul_assoc (probeCost f)]
    exact mul_le_mul_of_nonneg_left b.scale hn

end Critical.Trajectory.FirstContact
