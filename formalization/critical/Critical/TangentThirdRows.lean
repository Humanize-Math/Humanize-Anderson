import Critical.TangentThirdConvert
import Critical.TangentThirdSignal

noncomputable section
namespace Critical.Trajectory.FirstContact.Outer
open PAM4D FixedMass MeasureTheory Modes Stay Filter Topology
open scoped FixedMass InnerProductSpace ComplexConjugate
local instance r3RowsFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
local instance r3RowsTop : TopologicalSpace.SeparableSpace UnitTorusL2 := separableSpace_unitTorusL2
set_option maxHeartbeats 320000
variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
local notation "μ" => (P : Measure Ω)
local notation "Op" => UnitTorusOperator
local notation "H" => UnitTorusL2
variable {M N : Op} {f g : H} {A B C D r : ℝ} {X Y : Ω → ℂ}


open Modulation ProbabilityTheory
namespace Residual
open Tangent.Cubic (avg)
local notation "τ₃" => Tangent.Cubic.triple
variable {Z F G J : Ω → ℂ} {L E t w : ℝ}

open Shield.Alarm Shield.Alarm.Mass
open Shield.Method.Vary.Gauge.Shot (Scale)
open Tangent.Origin (root hundred grows)
open scoped ENNReal
variable {x x' : UnitTorus} {R κ τ ε g : ℝ} {Λ : Ω → ℝ}

namespace ThirdLocal
variable {q d s b : ℝ} {a r ξ η l k : Op} {u v : H}

open Shield.Method.Vary.Gauge.Shot (liftOp)
open Born
variable {δ γ c : ℝ} (y : Contact Ω δ)
  (φ ψ : UnitTorusMollifier)
  (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
  (i : Cutoff)
local notation "bare₀" => fun z => ((y.S:ℂ) • y.bare z : Op)
local notation "ξ₀" => source φ W i y.S γ
local notation "η₀" => source ψ W i y.S γ
local notation "K₀" => y.a.shortGreen y.s
local notation "F₀" => freeNoise φ W i γ
local notation "T₀" => freeNoise ψ W i γ

def switched (y : Contact Ω δ) (ψ : UnitTorusMollifier)
    (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (i : Cutoff) (γ : ℝ) (z : Ω) : Op :=
  let L : Op := 1+liftOp y z
  L.adjoint * freeNoise ψ W i γ z * L

def plusMass (y : Contact Ω δ) (c : ℝ) (z : Ω) := y.field z + massDrift c

def reached (F G : Ω → Op) (K : Op) (z : Ω) := F z * K * G z

theorem switched_apply (z : Ω) (γ : ℝ) :
    slab (switched y ψ W i γ) u v z = Touch.core W i y ψ γ u v z := by
  simp only [slab,switched,ContinuousLinearMap.mul_apply,
    ContinuousLinearMap.adjoint_inner_right,ContinuousLinearMap.add_apply,
    ContinuousLinearMap.one_apply,lift_eq,Touch.core,state,sub_eq_add_neg]

variable {y φ ψ W i} {z : Ω}

theorem point_value
    (h : Operators ((bare₀) z) (drift y c) (ξ₀ z) (η₀ z)
      (liftOp y z) (normalized y) (1/δ) d q)
    (hf : Ready ((bare₀) z) (drift y c) (ξ₀ z) (η₀ z) (liftOp y z) u q d y.S R x)
    (hg : Ready ((bare₀) z) (drift y c) (ξ₀ z) (η₀ z) (liftOp y z) v q d y.S R x') :
    Trio ((y.S:ℂ)*slab (plusMass y c) u v z) ((y.S:ℂ)*slab F₀ u v z)
      ((y.S:ℂ)*slab (reached F₀ F₀ K₀) u v z) y.S q
      (valueFee (1/δ)) (valueThird (1/δ)) := by
  have hh := value h hf hg
  rw [scaled_value,normalized_eq] at hh
  simpa only [slab,plusMass,source,reached,wave,ContinuousLinearMap.smul_apply,
    ContinuousLinearMap.mul_apply,inner_smul_right] using hh

theorem point_signal
    (h : Operators ((bare₀) z) (drift y c) (ξ₀ z) (η₀ z)
      (liftOp y z) (normalized y) (1/δ) d q)
    (hf : Ready ((bare₀) z) (drift y c) (ξ₀ z) (η₀ z) (liftOp y z) u q d y.S R x)
    (hg : Ready ((bare₀) z) (drift y c) (ξ₀ z) (η₀ z) (liftOp y z) v q d y.S R x') :
    Trio ((y.S:ℂ)*slab (switched y ψ W i γ) u v z) ((y.S:ℂ)*slab T₀ u v z)
      ((y.S:ℂ)*slab (reached T₀ F₀ K₀ + reached F₀ T₀ K₀) u v z) y.S q
      (signalFee (1/δ)) (signalThird (1/δ)) := by
  have hh := signal h hf hg
  rw [scaled_core,normalized_eq,normalized_eq] at hh
  rw [switched_apply]
  simpa only [slab,source,reached,wave,ContinuousLinearMap.smul_apply,
    ContinuousLinearMap.mul_apply,inner_smul_right,Pi.add_apply,ContinuousLinearMap.add_apply,
    inner_add_right,mul_add] using hh

end ThirdLocal

end Residual
end Critical.Trajectory.FirstContact.Outer
