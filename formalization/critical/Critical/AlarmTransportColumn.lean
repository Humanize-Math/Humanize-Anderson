import Critical.AlarmTransportMoment
import Critical.AlarmMeanRelative

/-! Regularity of both relative marginals for a fixed target smoothing.
Their derivatives are genuine expectations of the three product-rule
insertions of the velocity, using the centered velocity column. -/
noncomputable section
namespace Critical.Shield.Alarm.Mass
open Filter MeasureTheory ProbabilityTheory PAM4D FixedMass Set ShortTest
open scoped FixedMass InnerProductSpace Topology ComplexConjugate
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
local instance : TopologicalSpace.SeparableSpace UnitTorusL2 := separableSpace_unitTorusL2
set_option maxHeartbeats 920000

variable {Z : Type} [MeasurableSpace Z] {a b : ℝ} (μ : Measure Z) [IsProbabilityMeasure μ]
    {V D : ℝ → Z → UnitTorusOperator}

def centeredMode (T : Z → UnitTorusOperator) (z : Z) :=
  Kernel.constant T z - ∫ w, Kernel.constant T w ∂μ

def crossed (V D : Z → UnitTorusOperator) (y : ℝ) (z : Z) :=
  correlation (smoothColumn μ D y z) (smoothColumn μ V y z) +
    correlation (smoothColumn μ V y z) (smoothColumn μ D y z)

def pairSource (V D : Z → UnitTorusOperator) (y : ℝ) :=
  ∫ z, crossed μ V D y z ∂μ

def cubicSource (V D : Z → UnitTorusOperator) (y : ℝ) :=
  ∫ z, (centeredMode μ V z:ℂ) • crossed μ V D y z +
    (centeredMode μ D z:ℂ) • auto (smoothColumn μ V y z) ∂μ

structure Column (a b : ℝ) (V : ℝ → Z → UnitTorusOperator) where
  x : Moment a b (fun t => Kernel.constant (V t))
  f : VectorMoment a b (fun t z => V t z unitVector)

namespace Column
variable (c : Column a b V) (w : Column a b D)
  (hd : ∀ t ∈ Ioo a b, ∀ z, HasDerivAt (fun x => V x z unitVector) (D t z unitVector) t)
  (hx : ∀ t ∈ Ioo a b, ∀ z, HasDerivAt (fun x => Kernel.constant (V x) z) (Kernel.constant (D t) z) t)

include c in
theorem mean_bound {t : ℝ} (ht : t ∈ Icc a b) :
    |∫ z, Kernel.constant (V t) z ∂μ| ≤ c.x.bound := by
  rw [← Real.norm_eq_abs]
  refine (norm_integral_le_of_norm_le (integrable_const c.x.bound) ?_).trans_eq (by simp)
  exact .of_forall fun z => by rw [Real.norm_eq_abs]; exact c.x.size t ht z

def scalar : Moment a b (fun t => centeredMode μ (V t)) where
  bound := c.x.bound + c.x.bound
  nonneg := add_nonneg c.x.nonneg c.x.nonneg
  size _ ht _ := (abs_sub _ _).trans (add_le_add (c.x.size _ ht _) (c.mean_bound μ ht))
  meas _ ht := (c.x.meas _ ht).sub measurable_const
  cont z := (c.x.cont z).sub c.x.mean_cont

def smooth (y : ℝ) : VectorMoment a b (fun t => smoothColumn μ (V t) y) where
  bound := c.f.bound + c.x.bound
  nonneg := add_nonneg c.f.nonneg c.x.nonneg
  size t ht z := by
    refine ((torusFourierHeat _ _).le_opNorm _).trans
      ((mul_le_of_le_one_left (norm_nonneg _) (torusFourierHeat_norm_le _ _)).trans ?_)
    refine (norm_sub_le _ _).trans (add_le_add (c.f.size _ ht _) ?_)
    rw [norm_smul,Complex.norm_real,Real.norm_eq_abs,
      show ‖unitVector‖ = 1 from (torusOperatorMode_orthonormal 1).norm_eq_one _,mul_one]
    exact c.mean_bound μ ht
  meas _ ht := (torusFourierHeat _ _).measurable.comp ((c.f.meas _ ht).sub measurable_const)
  cont z := (torusFourierHeat _ _).continuous.comp_continuousOn
    ((c.f.cont z).sub ((Complex.continuous_ofReal.comp_continuousOn
      (c.x.mean_cont (μ := μ))).smul continuousOn_const))

include c in
theorem pair_cont (y : ℝ) : ContinuousOn (fun t => covariant μ (V t) y) (Icc a b) := by
  simp only [covariant,marginal,Complex.ofReal_one,one_smul]
  exact ((c.smooth μ y).pair (c.smooth μ y)).mean_cont

include c in
theorem cubic_cont (y : ℝ) : ContinuousOn (fun t => connectedThird μ (V t) y) (Icc a b) :=
  (((c.smooth μ y).pair (c.smooth μ y)).weight (c.scalar μ)).mean_cont

include c w hd hx

theorem smooth_deriv (y : ℝ) {t : ℝ} (ht : t ∈ Ioo a b) (z : Z) :
    HasDerivAt (fun s => smoothColumn μ (V s) y z) (smoothColumn μ (D t) y z) t := by
  let T := (torusFourierHeat (radiusTime y/8)
    (show 0 ≤ radiusTime y/8 by have := pos y; positivity) : UnitTorusOperator).restrictScalars ℝ
  have he := Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt t (c.x.mean_deriv w.x (μ := μ) hx ht)
  exact T.hasFDerivAt.comp_hasDerivAt t ((hd t ht z).sub (he.smul_const unitVector))

theorem crossed_deriv (y : ℝ) {t : ℝ} (ht : t ∈ Ioo a b) (z : Z) :
    HasDerivAt (fun s => auto (smoothColumn μ (V s) y z)) (crossed μ (V t) (D t) y z) t := by
  have hs := c.smooth_deriv μ w hd hx y ht z
  exact (cross.hasFDerivAt.comp_hasDerivAt t hs).clm_apply hs

theorem pair_deriv (y : ℝ) {t : ℝ} (ht : t ∈ Ioo a b) :
    HasDerivAt (fun s => covariant μ (V s) y) (pairSource μ (V t) (D t) y) t := by
  simp only [covariant,marginal,Complex.ofReal_one,one_smul]
  let X := c.smooth μ y
  let Y := w.smooth μ y
  exact (X.pair X).mean_deriv ((Y.pair X).add (X.pair Y)) (μ := μ)
    (fun _ hs => c.crossed_deriv μ w hd hx y hs) ht

theorem cubic_deriv (y : ℝ) {t : ℝ} (ht : t ∈ Ioo a b) :
    HasDerivAt (fun s => connectedThird μ (V s) y) (cubicSource μ (V t) (D t) y) t := by
  let X := c.smooth μ y
  let Y := w.smooth μ y
  let U := (X.pair X).weight (c.scalar μ)
  let W := (((Y.pair X).add (X.pair Y)).weight (c.scalar μ)).add ((X.pair X).weight (w.scalar μ))
  refine U.mean_deriv W (μ := μ) ?_ ht
  intro s hs z
  have hm := (hx s hs z).sub (c.x.mean_deriv w.x (μ := μ) hx hs)
  exact (Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt s hm).smul (c.crossed_deriv μ w hd hx y hs z)

end Column
end Critical.Shield.Alarm.Mass
