import Critical.ModulationModes
import Critical.CubeLift

/-! A uniform spatial Lipschitz bound including cells intersecting
the seam of the torus. -/
noncomputable section
namespace Critical.Trajectory.FirstContact.Outer.Modulation
open PAM4D FixedMass MeasureTheory Modes Stay Filter Topology
open scoped FixedMass InnerProductSpace ComplexConjugate
local instance modLipFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
local instance modLipTop : TopologicalSpace.SeparableSpace UnitTorusL2 := separableSpace_unitTorusL2
set_option maxHeartbeats 320000
variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
local notation "μ" => (P : Measure Ω)
local notation "Op" => UnitTorusOperator
local notation "H" => UnitTorusL2
variable {M N : Op} {f g : H} {A B C D r : ℝ} {X Y : Ω → Op}

open TwoLoop.Return
local notation "I" => Grid 4
variable (k : I)


theorem angular_bound (hk : squareSum (periodicFrequency 1 k) ≤ 128) (j : Fin 4) :
    ‖Cube.angular k j‖ ≤ 16 := by
  have hj : (periodicFrequency 1 k j)^2 ≤ squareSum (periodicFrequency 1 k) :=
    Finset.single_le_sum (f := fun i => (periodicFrequency 1 k i)^2)
      (fun _ _ => sq_nonneg _) (Finset.mem_univ _)
  have he : Cube.angular k j = (periodicFrequency 1 k j:ℂ)*Complex.I := by
    simp [Cube.angular,periodicFrequency,gridPoint]
    ring
  rw [he,norm_mul,Complex.norm_I,mul_one,Complex.norm_real,Real.norm_eq_abs]
  apply le_of_sq_le_sq _ (by norm_num)
  rw [sq_abs]
  exact (hj.trans hk).trans (by norm_num)

theorem spatial (hk : squareSum (periodicFrequency 1 k) ≤ 128) (x z : UnitTorus) :
    ‖phase k x - phase k z‖ ≤ 128*dist x z := by
  let a := ∑ j, Cube.phase z k x j
  have hb : ‖a‖ ≤ 64*dist x z := by
    have hh (j) : ‖Cube.phase z k x j‖ ≤ 16*dist x z := by
      rw [Cube.phase,norm_mul,Complex.norm_real]
      exact mul_le_mul (angular_bound k hk j)
        ((norm_le_pi_norm (Cube.liftAt z x) j).trans_eq (Cube.lift_norm z x))
        (norm_nonneg _) (by norm_num)
    exact (norm_sum_le _ _).trans ((Finset.sum_le_sum (fun j _ => hh j)).trans_eq
      (by simp; ring))
  have he : phase k x = phase k z*Complex.exp a := by
    unfold a
    rw [Complex.exp_sum]
    simpa [phase,torusFourierMonomial,torusOperatorModeFn] using Cube.centered z k x
  have hn (y) : ‖phase k y‖ = 1 := by
    simp [phase,torusFourierMonomial,norm_prod,Circle.norm_coe]
  by_cases ha : ‖a‖ < 1
  · have hh := Complex.locally_lipschitz_exp (r := 1) zero_le_one le_rfl 0 a
      (by simpa [norm_neg] using ha)
    simp only [Complex.exp_zero,norm_one,mul_one,sub_zero,one_add_one_eq_two] at hh
    rw [he,← mul_sub_one,norm_mul,hn,one_mul]
    linarith only [hh,hb]
  exact (norm_sub_le _ _).trans (by rw [hn,hn]; linarith only [le_of_not_gt ha,hb])

end Critical.Trajectory.FirstContact.Outer.Modulation
