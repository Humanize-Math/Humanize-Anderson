import Critical.SpatialSplit
import Critical.JointOffGaussianLink
import Critical.StaySums
import Critical.TangentStartSources

noncomputable section
namespace Critical.Trajectory.FirstContact.Outer.Start
open PAM4D FixedMass MeasureTheory Modes Filter Topology
open scoped FixedMass InnerProductSpace ComplexConjugate
local instance ovStartHeatFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
local instance ovStartHeatTop : TopologicalSpace.SeparableSpace UnitTorusL2 := separableSpace_unitTorusL2
set_option maxHeartbeats 320000
variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
local notation "μ" => (P : Measure Ω)
local notation "Op" => UnitTorusOperator
local notation "H" => UnitTorusL2
variable {M N : Op} {f g : H} {A B C D r : ℝ} {X Y : Ω → ℂ}

open TwoLoop.Return
local notation "I" => PAM4D.Grid 4


variable (φ : UnitTorusMollifier)
  (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
  (i : Cutoff)
  {v a b d t p c γ : ℝ}

open Ward Shield.RollingNoise.Six
open scoped NNReal ENNReal
local notation "ν" => (volume : Measure UnitTorus)


variable {δ : ℝ} (y : Contact Ω δ)
open Shield.Alarm.Mass
open Shield.Alarm.OffBall.Gaussian

def input (x : UnitTorus) := physicalHeatVector (L := 1) (show 0 < y.S/16 from
  div_pos y.positive (by norm_num)) x

def free (x : UnitTorus) := y.a.shortGreen y.s (input y x)

theorem coeff_cap (x : UnitTorus) (k : I) :
    ‖(torusOperatorFourierBasis 1).repr (free y x) k‖ ≤
      y.S * Real.exp (-(y.S/16)*frequency k) := by
  rw [free,input,← Shield.Spatial.green_eq,green_repr _ y.positive,norm_mul,
    HilbertBasis.repr_apply_apply,torusOperatorFourierBasis_apply,← inner_conj_symm,
    Complex.norm_conj,heat_coeff,norm_mul,Complex.norm_real,Complex.norm_real,
    Real.norm_of_nonneg (Real.exp_pos _).le,Real.norm_of_nonneg
      (cutoffGreenSymbol_pos y.positive (y.a.pos k)).le,
    show ‖torusOperatorModeFn 1 k x‖ = 1 by
      simp [torusOperatorModeFn,norm_prod,Circle.norm_coe],mul_one]
  exact mul_le_mul_of_nonneg_right (cutoffGreenSymbol_le_time (y.a.pos k)) (Real.exp_pos _).le

theorem weighted (hy : y.S ≤ 1) (x : UnitTorus) (k : I) :
    column y.S (free y x) k ≤ 32*Real.exp 1*y.S*Real.exp (-(y.S/32)*matrixSymbol 1 k) := by
  have hs := y.positive
  have h : weight y.S k ≤ 32*Real.exp (y.S/32*frequency k) := by
    unfold weight
    linarith only [Real.add_one_le_exp (y.S/32*frequency k)]
  refine (mul_le_mul (coeff_cap y x k) h (zero_le_one.trans (weight_one hs _))
    (by positivity)).trans ?_
  rw [matrixSymbol_one,massiveFrequency,show squareSum (periodicFrequency 1 k) = frequency k from rfl,
    show ∀ a b c : ℝ, a*b*(32*c) = 32*a*(b*c) by intros;ring,
    show ∀ a b c : ℝ, 32*a*b*c = 32*b*(a*c) by intros;ring,
    ← Real.exp_add,← Real.exp_add]
  exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith only [hy])) (by positivity)

open Stay (traceMass massive_trace traceMass_nonneg)
def heatCap := 32*Real.exp 1*(1024*traceMass+1)
theorem heatCap_pos : 0 < heatCap := by
  have := traceMass_nonneg
  unfold heatCap
  positivity

theorem free_controlled (hy : y.S ≤ 1) (x : UnitTorus) :
    Controlled y.S heatCap (free y x) := by
  intro u
  have hs := y.positive
  have hm := traceMass_nonneg
  have hc := heatCap_pos
  have h : ∑ k ∈ u, column y.S (free y x) k ≤ heatCap/y.S := by
    have hh := massive_trace (show matrixCube 1 (1/8) from fun i j => by simp)
      (div_pos hs (show (0:ℝ) < 32 by norm_num)) u
    refine (Finset.sum_le_sum (fun k _ => weighted y hy x k)).trans ?_
    rw [← Finset.mul_sum,le_div_iff₀ hs,heatCap]
    linarith only [mul_le_mul_of_nonneg_left hh (Real.exp_pos 1).le, Real.exp_pos 1]
  refine ⟨h,?_⟩
  have h' (k : I) : column y.S (free y x) k ≤ heatCap*y.S := by
    have hz : Real.exp (-(y.S/32)*matrixSymbol 1 k) ≤ 1 :=
      Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (by linarith only [hs])
        ((matrixHeat 1 (show matrixCube 1 (1/8) from fun i j => by simp)).pos k).le)
    refine (weighted y hy x k).trans ((mul_le_of_le_one_right (by positivity) hz).trans ?_)
    exact mul_le_mul_of_nonneg_right (le_mul_of_one_le_right (by positivity)
      (by linarith only [hm] : 1 ≤ 1024*traceMass+1)) hs.le
  calc
    _ ≤ ∑ k ∈ u, heatCap*y.S*column y.S (free y x) k := by
      refine Finset.sum_le_sum fun k _ => ?_
      rw [sq]
      exact mul_le_mul_of_nonneg_right (h' k)
        (mul_nonneg (norm_nonneg _) (zero_le_one.trans (weight_one hs _)))
    _ ≤ heatCap*y.S*(heatCap/y.S) := by
      rw [← Finset.mul_sum]
      exact mul_le_mul_of_nonneg_left h (by positivity)
    _ = _ := by field_simp;ring

end Critical.Trajectory.FirstContact.Outer.Start
