import Critical.AlarmFluxMixedSeries
import Critical.AlarmTransportDerivatives
import Critical.AlarmTransportResmooth

/-! Transporting the mixed relative kernel at a fixed target heat
width. Polarization keeps the two insertion positions explicit. -/
noncomputable section
namespace Critical.Shield.Alarm.OffBall.Source.Mark
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter Method Set Mass
open scoped ENNReal FixedMass Topology InnerProductSpace NNReal
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
local instance : TopologicalSpace.SeparableSpace UnitTorusL2 := separableSpace_unitTorusL2
set_option maxHeartbeats 960000

variable {Z : Type} [MeasurableSpace Z] {s t : ℝ} {V U D F : ℝ → Z → UnitTorusOperator}


def moving (a : RealAxis.HeatSymbol) (x y : ℝ) : UnitTorusL2 :=
  (2:ℂ) • Mass.green a (radiusTime x) (Mass.diagonal y) +
    ((2*Mass.link a x 0:ℝ):ℂ) • Mass.diagonal y

def movingSource (a : RealAxis.HeatSymbol) (x y : ℝ) : UnitTorusL2 :=
  (2:ℂ) • connector a x (Mass.diagonal y) +
    ((2*Mass.multiplier a x 0:ℝ):ℂ) • Mass.diagonal y

theorem moving_deriv (a : RealAxis.HeatSymbol) (x y : ℝ) :
    HasDerivAt (fun t => moving a t y) (movingSource a x y) x := by
  let T := (ContinuousLinearMap.apply ℂ UnitTorusL2 (Mass.diagonal y)).restrictScalars ℝ
  have h₁ := T.hasFDerivAt.comp_hasDerivAt x (deriv_green a x)
  have h₂ := Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt x ((link_deriv a x 0).const_mul 2)
  exact (h₁.const_smul (2:ℂ)).add (h₂.smul_const (Mass.diagonal y))

structure ColumnFlow (s t : ℝ) (V D : ℝ → Z → UnitTorusOperator) where
  field : Column s t V
  change : Column s t D
  deriv : ∀ x ∈ Ioo s t, ∀ z, HasDerivAt (fun u => V u z) (D x z) x

def columnOf (V : ℝ → Z → UnitTorusOperator)
    (f : VectorMoment s t (fun x z => V x z unitVector)) : Column s t V where
  f := f
  x := {
    bound := f.bound
    nonneg := f.nonneg
    size := by
      intro x hx z
      refine (Complex.abs_re_le_norm _).trans ((norm_inner_le_norm unitVector _).trans ?_)
      rw [show ‖unitVector‖ = 1 from (torusOperatorMode_orthonormal 1).norm_eq_one _,one_mul]
      exact f.size x hx z
    meas := fun x hx => Complex.continuous_re.measurable.comp
      ((innerSL ℂ unitVector).measurable.comp (f.meas _ hx))
    cont := fun z => Complex.continuous_re.comp_continuousOn
      ((innerSL ℂ unitVector).continuous.comp_continuousOn (f.cont z)) }

namespace ColumnFlow
variable (p : ColumnFlow s t V D) (q : ColumnFlow s t U F)

def add : ColumnFlow s t (V+U) (D+F) where
  field := columnOf _ (p.field.f.add q.field.f)
  change := columnOf _ (p.change.f.add q.change.f)
  deriv _ hx z := (p.deriv _ hx z).add (q.deriv _ hx z)

include p

theorem at_unit {x : ℝ} (hx : x ∈ Ioo s t) (z : Z) :
    HasDerivAt (fun u => V u z unitVector) (D x z unitVector) x :=
  ((ContinuousLinearMap.apply ℂ UnitTorusL2 unitVector).restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt x
    (p.deriv _ hx z)

theorem at_scalar {x : ℝ} (hx : x ∈ Ioo s t) (z : Z) :
    HasDerivAt (fun u => Kernel.constant (V u) z) (Kernel.constant (D x) z) x :=
  Complex.reCLM.hasFDerivAt.comp_hasDerivAt x
    (((innerSL ℂ unitVector).restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt x (p.at_unit hx z))

theorem cov_deriv (μ : Measure Z) [IsProbabilityMeasure μ] (y : ℝ) {x : ℝ} (hx : x ∈ Ioo s t) :
    HasDerivAt (fun u => covariant μ (V u) y) (pairSource μ (V x) (D x) y) x :=
  p.field.pair_deriv μ p.change (fun _ hu => p.at_unit hu) (fun _ hu => p.at_scalar hu) y hx

end ColumnFlow

variable (μ : Measure Z) [IsProbabilityMeasure μ]

def crossAt (V U : Z → UnitTorusOperator) (a : RealAxis.HeatSymbol) (x y : ℝ) :=
  let b := ProbabilityTheory.variance (Kernel.constant V) μ
  let m := ∫ z, Kernel.constant U z ∂μ
  crossColumn μ V U y - ((b*m:ℝ):ℂ) • moving a x y

def crossSource (V U D F : Z → UnitTorusOperator) (a : RealAxis.HeatSymbol) (x y : ℝ) :=
  let b := ProbabilityTheory.variance (Kernel.constant V) μ
  let m := ∫ z, Kernel.constant U z ∂μ
  let n := ∫ z, Kernel.constant F z ∂μ
  pairSource μ (V+U) (D+F) y - pairSource μ V D y - pairSource μ U F y -
    (((b*m:ℝ):ℂ) • movingSource a x y + ((drift μ V D*m + b*n:ℝ):ℂ) • moving a x y)

theorem cross_flow (p : ColumnFlow s t V D) (q : ColumnFlow s t U F)
    (a : RealAxis.HeatSymbol) (y : ℝ) :
    ContinuousOn (fun x => crossAt μ (V x) (U x) a x y) (Icc s t) ∧
    ∀ x ∈ Ioo s t, HasDerivAt (fun u => crossAt μ (V u) (U u) a u y)
      (crossSource μ (V x) (U x) (D x) (F x) a x y) x := by
  have hb := p.field.x.variance_cont (μ := μ)
  have hm := q.field.x.mean_cont (μ := μ)
  constructor
  · exact ((((p.add q).field.pair_cont μ y).sub (p.field.pair_cont μ y)).sub
      (q.field.pair_cont μ y)).sub ((Complex.continuous_ofReal.comp_continuousOn
        (hb.mul hm)).smul (fun x _ => (moving_deriv a x y).continuousAt.continuousWithinAt))
  intro x hx
  have hb' := p.field.x.variance_deriv p.change.x (μ := μ) (fun _ hu => p.at_scalar hu) hx
  have hm' := q.field.x.mean_deriv q.change.x (μ := μ) (fun _ hu => q.at_scalar hu) hx
  have hw := Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt x (hb'.mul hm')
  exact ((((p.add q).cov_deriv μ y hx).sub (p.cov_deriv μ y hx)).sub
    (q.cov_deriv μ y hx)).sub (hw.smul (moving_deriv a x y))

end Critical.Shield.Alarm.OffBall.Source.Mark

