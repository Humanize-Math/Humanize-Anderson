import Critical.TransitArcWeightedHeat
import Critical.TransitArcWeightedCell

noncomputable section
namespace Critical.Trajectory.FirstContact.Outer.Modulation
open PAM4D FixedMass MeasureTheory Modes Stay Filter Topology
open scoped FixedMass InnerProductSpace ComplexConjugate
local instance arcWeightedSumFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
local instance arcWeightedSumTop : TopologicalSpace.SeparableSpace UnitTorusL2 := separableSpace_unitTorusL2
set_option maxHeartbeats 240000
local notation "Op" => UnitTorusOperator
local notation "H" => UnitTorusL2
variable {M N : Op} {f g : H} {A B C D r : ℝ}

open TwoLoop.Return
local notation "I" => PAM4D.Grid 4
variable (k : I)

open Shield.Alarm Shield.Alarm.Mass Seed Set
variable {w κ : ℝ} {x y : UnitTorus} {b : Seed.Cover w}


variable {W : Fin b.n → ℝ}

open LinearFlow.Meter RealAxis
variable {α β γ : ℝ} {S T : Op}

def tripleCost (α β γ : ℝ) :=
  |α+β+γ| + |α*β+α*γ+β*γ| + |α*β*γ|

def threeWay (α β γ : ℝ) (M N T : Op) : Op :=
  ((α+β+γ:ℝ):ℂ) • M - ((α*β+α*γ+β*γ:ℝ):ℂ) • N +
    ((α*β*γ:ℝ):ℂ) • T

theorem CellDecay.combine (hM : CellDecay b M κ A W) (hN : CellDecay b N κ A W)
    (hT : CellDecay b T κ A W) (α β γ : ℝ) :
    CellDecay b (threeWay α β γ M N T) κ (tripleCost α β γ*A) W := by
  intro i j u v hu hv
  simp only [threeWay,ContinuousLinearMap.add_apply,ContinuousLinearMap.sub_apply,
    ContinuousLinearMap.smul_apply,inner_add_left,inner_sub_left,inner_smul_left,
    Complex.conj_ofReal]
  refine (norm_add_le _ _).trans ((add_le_add (norm_sub_le _ _) le_rfl).trans ?_)
  simp only [norm_mul,Complex.norm_real,Real.norm_eq_abs]
  refine (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (hM i j hu hv) (abs_nonneg (α+β+γ)))
    (mul_le_mul_of_nonneg_left (hN i j hu hv) (abs_nonneg (α*β+α*γ+β*γ))))
    (mul_le_mul_of_nonneg_left (hT i j hu hv) (mul_nonneg (mul_nonneg (abs_nonneg α) (abs_nonneg β)) (abs_nonneg γ)))).trans_eq ?_
  unfold tripleCost
  rw [abs_mul,abs_mul]
  ring

theorem CellDecay.left_three (h₁ : CellDecay b (T*M) κ A W)
    (h₂ : CellDecay b (T*T*M) κ A W) (h₃ : CellDecay b (T*T*T*M) κ A W)
    (α β γ : ℝ) : CellDecay b (threeHeat α β γ T*M) κ (tripleCost α β γ*A) W := by
  simpa only [threeHeat,threeWay,add_mul,sub_mul,smul_mul_assoc] using
    h₁.combine h₂ h₃ α β γ

theorem CellDecay.right_three (h₁ : CellDecay b (M*T) κ A W)
    (h₂ : CellDecay b (M*(T*T)) κ A W) (h₃ : CellDecay b (M*(T*T*T)) κ A W)
    (α β γ : ℝ) : CellDecay b (M*threeHeat α β γ T) κ (tripleCost α β γ*A) W := by
  simpa only [threeHeat,threeWay,mul_add,mul_sub,mul_smul_comm] using
    h₁.combine h₂ h₃ α β γ

end Critical.Trajectory.FirstContact.Outer.Modulation
