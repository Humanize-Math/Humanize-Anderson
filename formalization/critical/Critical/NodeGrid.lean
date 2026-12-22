import Critical.NodePerturb
import Critical.ReadoutLine
import Critical.NodeScales

/-! The exact two-parameter observation pencil written as a scalar
damped operator plus a fixed bounded perturbation. -/
noncomputable section
namespace Critical.Collar.Node
open PAM4D FixedMass MeasureTheory Modes Readout Filter Topology
open scoped FixedMass InnerProductSpace ComplexConjugate
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 530000

variable {A B : Readout.Hamiltonian} {P R S : UnitTorusOperator}
  {t C L : ℝ} {f k : UnitTorusL2}
open LocalAverage
variable {Z : Type} [MeasurableSpace Z] (b : Sample Z) (ω : Z)
  {c : ℝ} (s : Schedule c) (i j k : ℕ)

def addend := (s.data i).P * (s.data i).W j * (s.data i).P
def damping := (k:ℝ) * s.scalar i

theorem scalar_step (q : ℝ) (u : UnitTorusL2) :
    (k:ℂ) • scalarStep q u = -(Complex.I*(((k:ℝ)*q:ℝ):ℂ)) • u := by
  rw [scalarStep,ContinuousLinearMap.neg_apply,ContinuousLinearMap.smul_apply,
    ContinuousLinearMap.smul_apply,ContinuousLinearMap.one_apply,smul_neg,smul_smul,smul_smul,
    neg_smul]
  rw [Complex.ofReal_mul,Complex.ofReal_natCast, mul_comm Complex.I]

theorem form :
    grid (s.data i) (s.scalar i) (b.A ω) j k =
    drive (base b ω (damping s i k)) (addend s i j) := by
  refine LinearMap.ext fun u => ?_
  rw [grid_apply,scalar_step,drive_apply,base,LinearMap.sub_apply,LinearMap.smul_apply,
    Submodule.subtype_apply,damping,addend,neg_smul]
  abel

theorem size_addend :
    ‖(((s.d i)^2:ℝ):ℂ) • addend s i j‖ = (s.d i)^2*‖addend s i j‖ := by
  rw [norm_smul (((s.d i)^2:ℝ):ℂ) (addend s i j),Complex.norm_real,Real.norm_of_nonneg (sq_nonneg _)]

theorem damping_pos (hk : 0 < k) : 0 < damping s i k :=
  mul_pos (by exact_mod_cast hk) (s.scalar_pos i)

theorem exponent (hk : 0 < k) :
    1 + ‖addend s i j‖*(damping s i k)⁻¹ ≤
      1 + ‖(((s.d i)^2:ℝ):ℂ) • addend s i j‖*((s.z i)^2)⁻¹ := by
  have he : s.scalar i ≤ damping s i k :=
    le_mul_of_one_le_left (s.scalar_pos i).le (by exact_mod_cast hk)
  rw [size_addend]
  refine add_le_add le_rfl ((mul_le_mul_of_nonneg_left (inv_anti₀ (s.scalar_pos i) he) (norm_nonneg (addend s i j))).trans_eq ?_)
  rw [Schedule.scalar,inv_div,div_eq_mul_inv]
  ring

end Critical.Collar.Node
