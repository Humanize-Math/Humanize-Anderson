import Critical.AlarmTransportColumn
import Critical.AlarmTransportKernel

/-! Differentiated projected kernels. The moving variance contributes
both a diagonal term and the derivative of the coefficient of the
central slot. The derivative of the slot itself consists of four
moving heat connectors and two zero-mode connectors. -/
noncomputable section
namespace Critical.Shield.Alarm.Mass
open Filter MeasureTheory ProbabilityTheory PAM4D FixedMass Set
open scoped FixedMass InnerProductSpace Topology
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 920000

def changingSlot (a : RealAxis.HeatSymbol) (x y : ℝ) : UnitTorusL2 :=
  (4:ℂ) • connector a x (diagonal y) +
    ((2*multiplier a x 0:ℝ):ℂ) • diagonal y

theorem link_deriv (a : RealAxis.HeatSymbol) (x : ℝ) (k : Grid 4) :
    HasDerivAt (fun t => link a t k) (multiplier a x k) x :=
  (hasDerivAt_cutoffGreenSymbol (a.pos k)).scomp x (radius_deriv x)

theorem slot_deriv (a : RealAxis.HeatSymbol) (x y : ℝ) :
    HasDerivAt (fun t => slot a t y) (changingSlot a x y) x := by
  let T := (ContinuousLinearMap.apply ℂ UnitTorusL2 (diagonal y)).restrictScalars ℝ
  have h₁ := T.hasFDerivAt.comp_hasDerivAt x (deriv_green a x)
  have h₂ := Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt x ((link_deriv a x 0).const_mul 2)
  exact (h₁.const_smul (4:ℂ)).add (h₂.smul_const (diagonal y))

variable {Z : Type} [MeasurableSpace Z] (μ : Measure Z) [IsProbabilityMeasure μ]

def drift (V D : Z → UnitTorusOperator) :=
  Moment.drift μ (Kernel.constant V) (Kernel.constant D)

def pairDerivative (V D : Z → UnitTorusOperator) (y : ℝ) :=
  pairSource μ V D y - (drift μ V D:ℂ) • diagonal y

def cubicDerivative (V D : Z → UnitTorusOperator)
    (a : RealAxis.HeatSymbol) (b x y : ℝ) :=
  cubicSource μ V D y - (((b^2:ℝ):ℂ) • changingSlot a x y +
    ((2*b*drift μ V D:ℝ):ℂ) • slot a x y)

namespace Column
variable {s t : ℝ} {V D : ℝ → Z → UnitTorusOperator} (c : Column s t V) (w : Column s t D)
  (hd : ∀ u ∈ Ioo s t, ∀ z, HasDerivAt (fun x => V x z unitVector) (D u z unitVector) u)
  (hx : ∀ u ∈ Ioo s t, ∀ z, HasDerivAt (fun x => Kernel.constant (V x) z) (Kernel.constant (D u) z) u)

local notation "b" => fun x => ProbabilityTheory.variance (Kernel.constant (V x)) μ

include c in
theorem two_cont (y : ℝ) :
    ContinuousOn (fun x => twoAt μ (V x) ((b) x) y) (Icc s t) :=
  (c.pair_cont μ y).sub ((Complex.continuous_ofReal.comp_continuousOn
    (c.x.variance_cont (μ := μ))).smul continuousOn_const)

include c in
theorem three_cont (a : RealAxis.HeatSymbol) (y : ℝ) :
    ContinuousOn (fun x => threeAt μ (V x) a ((b) x) x y) (Icc s t) :=
  (c.cubic_cont μ y).sub ((Complex.continuous_ofReal.comp_continuousOn
    ((c.x.variance_cont (μ := μ)).pow 2)).smul
      (fun x _ => (slot_deriv a x y).continuousAt.continuousWithinAt))

include c w hd hx

theorem two_deriv (y : ℝ) {x : ℝ} (h : x ∈ Ioo s t) :
    HasDerivAt (fun u => twoAt μ (V u) ((b) u) y)
      (pairDerivative μ (V x) (D x) y) x :=
  (c.pair_deriv μ w hd hx y h).sub ((Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt x
    (c.x.variance_deriv w.x (μ := μ) hx h)).smul_const (diagonal y))

theorem three_deriv (a : RealAxis.HeatSymbol) (y : ℝ) {x : ℝ} (h : x ∈ Ioo s t) :
    HasDerivAt (fun u => threeAt μ (V u) a ((b) u) u y)
      (cubicDerivative μ (V x) (D x) a ((b) x) x y) x := by
  have hv : HasDerivAt (fun u => ((b) u)^2) (2*((b) x)*drift μ (V x) (D x)) x := by
    simpa only [drift,Nat.cast_ofNat,Nat.reduceSub,pow_one] using
      (c.x.variance_deriv w.x (μ := μ) hx h).pow 2
  exact (c.cubic_deriv μ w hd hx y h).sub
    ((Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt x hv).smul (slot_deriv a x y))

end Column
end Critical.Shield.Alarm.Mass
