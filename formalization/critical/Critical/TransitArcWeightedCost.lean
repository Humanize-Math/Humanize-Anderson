import Critical.TransitArcWeightedSum

noncomputable section
namespace Critical.Trajectory.FirstContact.Outer.Modulation
open PAM4D FixedMass MeasureTheory Modes Stay Filter Topology
open scoped FixedMass InnerProductSpace ComplexConjugate
local instance arcWeightedCostFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
local instance arcWeightedCostTop : TopologicalSpace.SeparableSpace UnitTorusL2 := separableSpace_unitTorusL2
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

def tripleMax := 3*Real.exp 1 + 3*Real.exp 1^2 + Real.exp 1^3

def filterCost (d : HeatSymbol) (r : ℝ) (k : I) :=
  tripleCost (heatRefund d r 0) (heatRefund d r k) (heatRefund d r (-k))

theorem filter_bound (d : HeatSymbol) (hr : 0 < r) (hu : r ≤ 1/512) (hk : frequency k ≤ 128) :
    0 ≤ filterCost d r k ∧ filterCost d r k ≤ tripleMax := by
  have he (j : I) (hj : frequency j ≤ 128) :
      0 ≤ heatRefund d r j ∧ heatRefund d r j ≤ Real.exp 1 := by
    rw [heatRefund,freeHeatSymbol,← Real.exp_neg]
    refine ⟨(Real.exp_pos _).le,Real.exp_le_exp.mpr ?_⟩
    have hc : d.ω j ≤ 257 := by linarith only [d.upper j,hj]
    linarith only [hu,mul_le_mul_of_nonneg_left hc hr.le]
  have h₀ : frequency (0:I) ≤ 128 := by norm_num [frequency,gridPoint]
  have hm : frequency (-k) ≤ 128 := by
    simpa only [frequency,gridPoint,Pi.neg_apply,Int.cast_neg,mul_neg,neg_sq] using hk
  obtain ⟨h₁,h₁'⟩ := he _ h₀
  obtain ⟨h₂,h₂'⟩ := he _ hk
  obtain ⟨h₃,h₃'⟩ := he _ hm
  unfold filterCost tripleCost
  refine ⟨by positivity,?_⟩
  rw [abs_of_nonneg (by positivity),abs_of_nonneg (by positivity),abs_of_nonneg (by positivity)]
  let E := Real.exp 1
  have hv : tripleMax = (E+E+E)+(E*E+E*E+E*E)+E*E*E := by
    unfold E tripleMax; ring
  rw [hv]
  unfold E
  gcongr

end Critical.Trajectory.FirstContact.Outer.Modulation
