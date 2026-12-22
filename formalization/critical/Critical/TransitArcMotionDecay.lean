import Critical.TransitArcMotionCap

noncomputable section
namespace Critical.LinearFlow.Meter
open Set MeasureTheory Filter Topology PAM4D FixedMass Readout
open scoped FixedMass InnerProductSpace ComplexConjugate
set_option maxHeartbeats 260000
local notation "Op" => UnitTorusOperator
local notation "E₀" => UnitTorusL2
local instance arcMotionDecaySeparable : TopologicalSpace.SeparableSpace UnitTorusL2 :=
  separableSpace_unitTorusL2
local instance arcMotionDecayFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
local instance arcMotionDecayProb : IsProbabilityMeasure (volume : Measure UnitTorus) :=
  ⟨by rw [torusVolume4]; norm_num⟩

open Shield Shield.Alarm Shield.Alarm.Mass Seed ProbabilityTheory
local notation "ν₁" => (volume : Measure UnitTorus)
variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {t w A B K D κ R r : ℝ} {b : Seed.Cover w} {x y : UnitTorus} {u v : E₀}
  {M : Op}


variable {f : Grid 4 → ℝ} {a : Coordinates.Kinetic}


open Shield.Alarm.OffBall.Source
variable {γ α β : ℝ} {U V : Op}



variable {hr : 0 < r}

theorem MotionRow.toCol (h : MotionRow hr U x w B β)
    (hs : ∀ a b, ⟪U a,b⟫_ℂ = ⟪a,U b⟫_ℂ) : MotionCol hr U x w B β := by
  intro z
  have he := h z
  rw [physicalHeatSmoothedKernel,← hs,norm_inner_symm]
  unfold Shield.Alarm.OffBall.Source.edge
  rw [dist_comm]
  exact he

theorem motion_row (h : OuterCap hr U w B β) (g : OuterCap hr V w B β)
    (_hw : 0 < w) (_hB : 0 ≤ B) (hK : 0 ≤ K) :
    MotionRow hr (U-V) x w (2*B+K) β := by
  intro y
  have hh := add_le_add (h x y) (g x y)
  simp only [physicalHeatSmoothedKernel,ContinuousLinearMap.sub_apply,inner_sub_right] at hh ⊢
  refine (norm_sub_le _ _).trans (hh.trans ?_)
  rw [← add_mul,← add_div,← two_mul]
  exact mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right
    (le_add_of_nonneg_right hK) (sq_nonneg _)) (Real.exp_pos _).le

theorem MotionRow.decrease (h : MotionRow hr U x w B β)
    (hw : 0 < w) (hB : 0 ≤ B) (hb : 0 < β) : MotionRow hr U x w B (β/2) := by
  intro y
  refine (h y).trans ?_
  exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
    (mul_le_mul_of_nonneg_right (neg_le_neg (half_le_self hb.le)) (by positivity))) (by positivity)

theorem MotionRow.decay (h : MotionRow hr U x w B β) (hw : 0 < w) (hB : 0 ≤ B)
    (hl : ∀ z, w^2*‖physicalHeatSmoothedKernel hr U (x,z)‖ ≤ B*Real.exp (-κ*(R/w))) :
    MotionRow hr U x w (B*Real.exp (-(κ/2)*(R/w))) (β/2) := by
  intro z
  rw [mul_div_right_comm, mul_assoc]
  unfold Shield.Alarm.OffBall.Source.edge
  rw [← Real.exp_add]
  rcases le_total (β*(dist x z/w)) (κ*(R/w)) with he|he
  · have hh := hl z
    rw [mul_comm,← le_div_iff₀ (sq_pos_of_pos hw),mul_div_right_comm] at hh
    exact hh.trans (mul_le_mul_of_nonneg_left
      (Real.exp_le_exp.mpr (by linarith only [he])) (by positivity))
  exact (h z).trans (mul_le_mul_of_nonneg_left
    (Real.exp_le_exp.mpr (by linarith only [he])) (by positivity))

end Critical.LinearFlow.Meter
