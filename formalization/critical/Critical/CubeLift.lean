import Critical.SeedPaint
import FixedMass.RareRayleighDilationBall

/-! A centered chart works also for cells straddling a boundary.
In this chart each basis vector is a constant of modulus one times a
product of four scalar exponentials. -/
noncomputable section
namespace Critical.Cube
open PAM4D FixedMass MeasureTheory ShortTest Modes Seed Readout Filter
open scoped FixedMass InnerProductSpace ComplexConjugate Topology
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 440000

def liftAt (z x : UnitTorus) := rareCenteredRepresentative 1 (x-z)

theorem lift_measurable (z : UnitTorus) : Measurable (liftAt z) :=
  (rareCenteredRepresentative_measurable 1).comp (measurable_id.sub_const z)

theorem lift_norm (z x : UnitTorus) : ‖liftAt z x‖ = dist x z := by
  have he := rareCenteredProjection_dist_zero 1 (rareCenteredRepresentative_mem 1 (x-z))
  rw [torusProjection4_rareCenteredRepresentative] at he
  rw [← dist_sub_right x z z,sub_self]
  exact he.symm

theorem lift_bound (z x : UnitTorus) (i : Fin 4) : ‖liftAt z x i‖ ≤ 1 := by
  have h := rareCenteredRepresentative_mem 1 (x-z) i (Set.mem_univ _)
  rw [Real.norm_eq_abs]
  exact abs_le.mpr ⟨le_trans (by norm_num : -(1:ℝ) ≤ -1/2) h.1,
    h.2.le.trans (by norm_num : (1:ℝ)/2 ≤ 1)⟩

def angular (k : Grid 4) (i : Fin 4) : ℂ := 2 * Real.pi * Complex.I * k i
def phase (z : UnitTorus) (k : Grid 4) (x : UnitTorus) (i : Fin 4) :=
  angular k i * (liftAt z x i : ℂ)

theorem circle (z : UnitTorus) (k : Grid 4) (x : UnitTorus) (i : Fin 4) :
    fourier (k i) ((x-z) i) = Complex.exp (phase z k x i) := by
  have hu : (liftAt z x i : AddCircle (1:ℝ)) = (x-z) i :=
    congrFun (torusProjection4_rareCenteredRepresentative 1 (x-z)) i
  rw [← hu,fourier_coe_apply,Complex.ofReal_one,div_one]
  rfl

theorem phase_norm (z : UnitTorus) (k : Grid 4) (x : UnitTorus) (i : Fin 4) :
    ‖Complex.exp (phase z k x i)‖ = 1 := by
  rw [← circle]
  exact Circle.norm_coe _

theorem mode_norm (k : Grid 4) (z : UnitTorus) : ‖torusOperatorModeFn 1 k z‖ = 1 := by
  simp only [torusOperatorModeFn,inv_one,one_pow,Complex.ofReal_one,one_mul,norm_prod,
    show ∀ j, ‖fourier (k j) (z j)‖ = 1 from fun _ => Circle.norm_coe _,Finset.prod_const_one]

theorem centered (z : UnitTorus) (k : Grid 4) (x : UnitTorus) :
    torusOperatorModeFn 1 k x =
      torusOperatorModeFn 1 k z * ∏ i, Complex.exp (phase z k x i) := by
  simp only [torusOperatorModeFn,inv_one,one_pow,Complex.ofReal_one,one_mul]
  rw [← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [← circle]
  have he : x i = z i + (x-z) i := by simp
  conv_lhs => rw [he]
  simp only [fourier_apply,smul_add,AddCircle.toCircle_add,Circle.coe_mul]

end Critical.Cube
