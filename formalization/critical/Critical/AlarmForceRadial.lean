import Critical.AlarmForceMiddle
import Critical.AlarmMaskRadial

/-! The two spatial integrations at a split. The insertion supplies
one connecting exponential. Two thirds of its rate are reserved to bridge
the distance between independent cumulants in a binary term. -/
noncomputable section
namespace Critical.Shield.Alarm.Mass
open Filter MeasureTheory ProbabilityTheory PAM4D FixedMass Set ShortTest
open scoped FixedMass InnerProductSpace Topology ComplexConjugate
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
local instance : IsProbabilityMeasure (volume : Measure UnitTorus) :=
  ⟨by rw [torusVolume4]; norm_num⟩
local instance : TopologicalSpace.SeparableSpace UnitTorusL2 := separableSpace_unitTorusL2

set_option maxHeartbeats 920000


namespace Force
variable {κ γ w C D U x : ℝ} {a : RealAxis.HeatSymbol} {p q : UnitTorus}

def anchor (κ w : ℝ) (p q : UnitTorus) (y : Pair) :=
  radial κ w (p-q) * radial κ w (y.1-p) * Real.exp (2*κ*(dist y.1 y.2/w))

def bridges (κ w : ℝ) (p : UnitTorus) (y : Pair) :=
  radial κ w (y.1-p) * radial κ w (y.2-y.1)

theorem bridges_cont : Continuous (bridges κ w p) :=
  ((radial_cont _ _).comp (continuous_fst.sub continuous_const)).mul
    ((radial_cont _ _).comp (continuous_snd.sub continuous_fst))

theorem bridges_int (d : SpatialCost κ C) (hw : 0 < w) (p : UnitTorus) :
    (∫ y, bridges κ w p y) ≤ (C*w^4)^2 := by
  have hc := d.bound
  have h₀ : Integrable (fun y : UnitTorus => radial κ w (y-p)) volume :=
    ((radial_cont _ _).comp (continuous_id.sub continuous_const)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have he : Integrable (bridges κ w p)
      ((volume : Measure UnitTorus).prod (volume : Measure UnitTorus)) :=
    bridges_cont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  refine (integral_prod _ he).le.trans
    ((integral_mono he.integral_prod_left (h₀.mul_const (C*w^4)) ?_).trans ?_)
  · intro y
    simp only [bridges,integral_const_mul]
    exact mul_le_mul_of_nonneg_left (d.shift hw y) (radial_pos _ _ _).le
  · rw [integral_mul_const,sq]
    exact mul_le_mul_of_nonneg_right (d.shift hw p) (by positivity)

theorem decay_pay (d : SpatialCost κ C) (hg : 3*κ ≤ γ) (hd : 0 ≤ D)
    (hk : ∀ y, ‖kernel a x y‖ ≤ D/(Real.exp x)^2 * Real.exp (-γ*(dist y.1 y.2/Real.exp x)))
    (hu : 0 ≤ U) {F : Pair → ℂ}
    (hf : ∀ y, ‖F y‖ ≤ U * anchor κ (Real.exp x) p q y) :
    expense a x F ≤ D*C^2 * (U*(Real.exp x)^6) * radial κ (Real.exp x) (p-q) := by
  let w := Real.exp x
  have hw : 0 < w := Real.exp_pos _
  let M := D/w^2 * U * radial κ w (p-q)
  have hm : 0 ≤ M := mul_nonneg (by positivity) (radial_pos _ _ _).le
  have h₀ (y : Pair) : ‖kernel a x y‖ * ‖F y‖ ≤ M*bridges κ w p y := by
    refine (mul_le_mul (hk y) (hf y) (norm_nonneg _) ((norm_nonneg _).trans (hk y))).trans ?_
    have he : Real.exp (-γ*(dist y.1 y.2/w)) * Real.exp (2*κ*(dist y.1 y.2/w)) ≤
        radial κ w (y.2-y.1) := by
      rw [radial_shift,← Real.exp_add,Real.exp_le_exp,← add_mul]
      exact mul_le_mul_of_nonneg_right (by linarith only [hg]) (div_nonneg dist_nonneg hw.le)
    refine le_trans (b := (M*radial κ w (y.1-p)) *
      (Real.exp (-γ*(dist y.1 y.2/w))*Real.exp (2*κ*(dist y.1 y.2/w)))) (le_of_eq ?_) ?_
    · unfold anchor M w
      ring
    · rw [bridges,← mul_assoc M]
      exact mul_le_mul_of_nonneg_left he (mul_nonneg hm (radial_pos _ _ _).le)
  have hi : Integrable (bridges κ w p) volume :=
    bridges_cont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  refine (integral_mono_of_nonneg (.of_forall fun _ => mul_nonneg (norm_nonneg _) (norm_nonneg _))
    (hi.const_mul M) (.of_forall h₀)).trans ?_
  rw [integral_const_mul]
  refine (mul_le_mul_of_nonneg_left (bridges_int d hw p) hm).trans_eq ?_
  unfold M w
  field_simp
  ring

end Force
end Critical.Shield.Alarm.Mass
