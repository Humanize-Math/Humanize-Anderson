import Critical.ModulationOverlap
import Critical.ModulationSteps
import Critical.AlarmMassInitial
import Critical.ResidualCut

noncomputable section
namespace Critical.Trajectory.FirstContact.Outer.Modulation
open PAM4D FixedMass MeasureTheory Modes Stay Filter Topology
open scoped FixedMass InnerProductSpace ComplexConjugate
local instance arcShellSumFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
local instance arcShellSumTop : TopologicalSpace.SeparableSpace UnitTorusL2 := separableSpace_unitTorusL2
set_option maxHeartbeats 240000
local notation "Op" => UnitTorusOperator
local notation "H" => UnitTorusL2
variable {M N : Op} {f g : H} {A B C D r : ℝ}

open TwoLoop.Return
local notation "I" => Grid 4
variable (k : I)

open Shield.Alarm Shield.Alarm.Mass Seed Set
variable {w κ : ℝ} {x y : UnitTorus} {b : Seed.Cover w}

theorem shell_schur {ι : Type*} [Fintype ι] (K : ι → ι → ℝ)
    (hk : ∀ i j, 0 ≤ K i j) (hs : ∀ i j, K i j = K j i)
    (hc : ∀ i, ∑ j, K i j ≤ C)
    (a b : ι → ℝ) (ha : ∑ i, a i^2 = A^2) (hb : ∑ i, b i^2 = B^2)
    (ha' : 0 < A) (hb' : 0 < B) :
    (∑ i, ∑ j, K i j*a i*b j) ≤ C*A*B := by
  have he (f : ι → ℝ) : ∑ i, ∑ j, K i j*(f i)^2 ≤ C*∑ i, f i^2 := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => ?_
    rw [← Finset.sum_mul]
    exact mul_le_mul_of_nonneg_right (hc i) (sq_nonneg _)
  have he' : (∑ i, ∑ j, K i j*b j^2) ≤ C*B^2 := by
    rw [Finset.sum_comm,← hb]
    exact le_trans (le_of_eq (Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl
      fun i _ => congrArg (fun r => r*b j^2) (hs i j))) (he b)
  apply le_of_mul_le_mul_left _ (show 0 < 2*A*B by positivity)
  have hh : 2*A*B*(∑ i, ∑ j, K i j*a i*b j) ≤
      B^2*(∑ i, ∑ j, K i j*a i^2) + A^2*(∑ i, ∑ j, K i j*b j^2) := by
    simp only [Finset.mul_sum,← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
    linarith only [mul_nonneg (hk i j) (sq_nonneg (B*a i - A*b j))]
  refine hh.trans ((add_le_add (mul_le_mul_of_nonneg_left (he a) (sq_nonneg _))
    (mul_le_mul_of_nonneg_left he' (sq_nonneg _))).trans_eq ?_)
  rw [ha]
  ring

def SpatialPair (M : Op) (w κ A : ℝ) : Prop :=
  ∀ {x y : UnitTorus} {u v : H}, Inside u x w → Inside v y w →
    ‖⟪M u,v⟫_ℂ‖ ≤ A*Real.exp (-κ*(dist x y/w))*‖u‖*‖v‖

end Critical.Trajectory.FirstContact.Outer.Modulation
