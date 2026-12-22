import Critical.TransitArcLegOuter

noncomputable section
namespace Critical.LinearFlow.Meter
open Set MeasureTheory Filter Topology PAM4D FixedMass Readout
open scoped FixedMass InnerProductSpace ComplexConjugate
set_option maxHeartbeats 260000
local notation "Op" => UnitTorusOperator
local notation "E₀" => UnitTorusL2
local instance arcLegOuterCapSeparable : TopologicalSpace.SeparableSpace UnitTorusL2 :=
  separableSpace_unitTorusL2
local instance arcLegOuterCapFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
local instance arcLegOuterCapProb : IsProbabilityMeasure (volume : Measure UnitTorus) :=
  ⟨by rw [torusVolume4]; norm_num⟩

open Shield Shield.Alarm Shield.Alarm.Mass Seed ProbabilityTheory
local notation "ν₁" => (volume : Measure UnitTorus)
variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {t w A B K D κ R r : ℝ} {b : Seed.Cover w} {x y : UnitTorus} {u v : E₀}
  {M : Op}


variable {f : Grid 4 → ℝ} {a : Coordinates.Kinetic}


open Shield.Alarm.OffBall.Source
variable {γ α β : ℝ} {U V : Op}


theorem outer_edge (hw : 0 < w) (hg : 0 < γ) (ha : 2*γ ≤ α) (hb : γ ≤ β)
    (x z y : UnitTorus) :
    edge α w x z*edge β w z y ≤ edge γ w x z*edge γ w x y := by
  unfold Shield.Alarm.OffBall.Source.edge
  rw [← Real.exp_add,← Real.exp_add,Real.exp_le_exp]
  have h : dist x y/w ≤ dist x z/w + dist z y/w := by
    rw [← add_div]
    exact div_le_div_of_nonneg_right (dist_triangle x z y) hw.le
  linarith only [mul_le_mul_of_nonneg_left h hg.le,mul_le_mul_of_nonneg_right ha
    (div_nonneg (dist_nonneg (x:=x) (y:=z)) hw.le),mul_le_mul_of_nonneg_right hb
    (div_nonneg (dist_nonneg (x:=z) (y:=y)) hw.le)]

def OuterCap (hr : 0 < r) (V : Op) (w B β : ℝ) : Prop :=
  ∀ x y, ‖physicalHeatSmoothedKernel hr V (x,y)‖ ≤ B/w^2*edge β w x y

theorem OuterCap.star {hr : 0 < r} (h : OuterCap hr V w B β) :
    OuterCap hr V.adjoint w B β := by
  intro x y
  rw [physicalHeatSmoothedKernel,ContinuousLinearMap.adjoint_inner_right,norm_inner_symm]
  unfold Shield.Alarm.OffBall.Source.edge
  rw [dist_comm]
  exact h y x

theorem OuterCap.left {hr : 0 < r} (h : OuterCap hr V w B β)
    (hw : 0 < w) (hg : 0 < γ) (ha : 2*γ ≤ α) (hb : γ ≤ β)
    (hc : edgeBound γ C) (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hf : Summable f) (hv : ∀ x y, ‖legWaves f (x-y)‖ ≤ A/w^6*edge α w x y) (x y : UnitTorus) :
    ‖physicalHeatSmoothedKernel hr (harmonics f*V) (x,y)‖ ≤ C*A*B/w^4*edge γ w x y := by
  have he (x y) : 0 ≤ edge γ w x y := (Real.exp_pos _).le
  have hu : 0 ≤ A/w^6*(B/w^2)*edge γ w x y :=
    mul_nonneg (by positivity) (he _ _)
  refine (leg_outer_integral hr V hf ?_ hu hw hc).trans_eq ?_
  · intro z
    refine (mul_le_mul (hv x z) (h z y) (norm_nonneg _) ((norm_nonneg _).trans (hv x z))).trans ?_
    have ht := mul_le_mul_of_nonneg_left (outer_edge hw hg ha hb x z y)
      (show 0 ≤ A/w^6*(B/w^2) by positivity)
    exact le_trans (le_of_eq (by ring)) (ht.trans_eq (by ring))
  field_simp
  ring

theorem OuterCap.right {hr : 0 < r} (h : OuterCap hr V w B β)
    (hw : 0 < w) (hg : 0 < γ) (ha : 2*γ ≤ α) (hb : γ ≤ β)
    (hc : edgeBound γ C) (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hf : Summable f) (hv : ∀ x y, ‖legWaves f (x-y)‖ ≤ A/w^6*edge α w x y) (x y : UnitTorus) :
    ‖physicalHeatSmoothedKernel hr (V*harmonics f) (x,y)‖ ≤ C*A*B/w^4*edge γ w x y := by
  rw [leg_outer_flip hr V hf]
  have hh := h.star.left hw hg ha hb hc hA hB hf hv y x
  unfold Shield.Alarm.OffBall.Source.edge at hh ⊢
  rw [dist_comm]
  exact hh

end Critical.LinearFlow.Meter
