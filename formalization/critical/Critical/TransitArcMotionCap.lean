import Critical.TransitArcLegOuterCross

noncomputable section
namespace Critical.LinearFlow.Meter
open Set MeasureTheory Filter Topology PAM4D FixedMass Readout
open scoped FixedMass InnerProductSpace ComplexConjugate
set_option maxHeartbeats 260000
local notation "Op" => UnitTorusOperator
local notation "E₀" => UnitTorusL2
local instance arcMotionCapSeparable : TopologicalSpace.SeparableSpace UnitTorusL2 :=
  separableSpace_unitTorusL2
local instance arcMotionCapFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
local instance arcMotionCapProb : IsProbabilityMeasure (volume : Measure UnitTorus) :=
  ⟨by rw [torusVolume4]; norm_num⟩

open Shield Shield.Alarm Shield.Alarm.Mass Seed ProbabilityTheory
local notation "ν₁" => (volume : Measure UnitTorus)
variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {t w A B K D κ R r : ℝ} {b : Seed.Cover w} {x y : UnitTorus} {u v : E₀}
  {M : Op}


variable {f : Grid 4 → ℝ} {a : Coordinates.Kinetic}


open Shield.Alarm.OffBall.Source
variable {γ α β : ℝ} {U V : Op}



def MotionRow (hr : 0 < r) (V : Op) (x : UnitTorus) (w B β : ℝ) :=
  ∀ y, ‖physicalHeatSmoothedKernel hr V (x,y)‖ ≤ B/w^2*edge β w x y

def MotionCol (hr : 0 < r) (V : Op) (y : UnitTorus) (w B β : ℝ) :=
  ∀ x, ‖physicalHeatSmoothedKernel hr V (x,y)‖ ≤ B/w^2*edge β w x y

theorem MotionRow.star {hr : 0 < r} (h : MotionRow hr V x w B β) :
    MotionCol hr V.adjoint x w B β := by
  intro z
  rw [physicalHeatSmoothedKernel,ContinuousLinearMap.adjoint_inner_right,norm_inner_symm]
  unfold Shield.Alarm.OffBall.Source.edge
  rw [dist_comm]
  exact h z

theorem MotionCol.left {hr : 0 < r} (h : MotionCol hr V y w B β)
    (hw : 0 < w) (hg : 0 < γ) (ha : 2*γ ≤ α) (hb : γ ≤ β)
    (hc : edgeBound γ C) (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hf : Summable f) (hv : ∀ x y, ‖legWaves f (x-y)‖ ≤ A/w^6*edge α w x y) (x : UnitTorus) :
    ‖physicalHeatSmoothedKernel hr (harmonics f*V) (x,y)‖ ≤ C*A*B/w^4*edge γ w x y := by
  have he (x y) : 0 ≤ edge γ w x y := (Real.exp_pos _).le
  have hu : 0 ≤ A/w^6*(B/w^2)*edge γ w x y :=
    mul_nonneg (by positivity) (he _ _)
  refine (leg_outer_integral hr V hf ?_ hu hw hc).trans_eq ?_
  · intro z
    refine (mul_le_mul (hv x z) (h z) (norm_nonneg _) ((norm_nonneg _).trans (hv x z))).trans ?_
    have ht := mul_le_mul_of_nonneg_left (outer_edge hw hg ha hb x z y)
      (show 0 ≤ A/w^6*(B/w^2) by positivity)
    exact le_trans (le_of_eq (by ring)) (ht.trans_eq (by ring))
  field_simp
  ring

theorem MotionRow.right {hr : 0 < r} (h : MotionRow hr V x w B β)
    (hw : 0 < w) (hg : 0 < γ) (ha : 2*γ ≤ α) (hb : γ ≤ β)
    (hc : edgeBound γ C) (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hf : Summable f) (hv : ∀ x y, ‖legWaves f (x-y)‖ ≤ A/w^6*edge α w x y) (y : UnitTorus) :
    ‖physicalHeatSmoothedKernel hr (V*harmonics f) (x,y)‖ ≤ C*A*B/w^4*edge γ w x y := by
  rw [leg_outer_flip hr V hf]
  have hh := h.star.left hw hg ha hb hc hA hB hf hv y
  unfold Shield.Alarm.OffBall.Source.edge at hh ⊢
  rw [dist_comm]
  exact hh

end Critical.LinearFlow.Meter
