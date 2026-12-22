import Critical.TangentFlowRegular
import Critical.TangentFourthEven


noncomputable section
namespace Critical.Tangent.Cubic
open PAM4D FixedMass MeasureTheory Modes Filter Topology
open scoped FixedMass InnerProductSpace ComplexConjugate
local instance ovNextFlowSourceMeanFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 320000
local notation "I" => PAM4D.Grid 4
variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}
variable {t : ℝ} {a : RealAxis.HeatSymbol}

open Shield.Alarm.Mass (radiusTime multiplier multiplier_pos pos)

open Shield.Alarm.Mass (green heat connector deriv_green heat_repr multiplier_sum)
local notation "H" => UnitTorusL2
local notation "Op" => UnitTorusOperator
local notation "e" => torusOperatorMode 1

open Shield.Method.Vary (kineticJet kineticJet_repr)
open Shield.Alarm.Mass (green_repr norm_heat heat_cont radius_deriv)
open Trajectory.Body (G kinetic cube)
local notation "State" => Trajectory.Body

attribute [local instance] Critical.fourier_separable
local instance ovNextSiteSourceMeanTop : TopologicalSpace.SeparableSpace UnitTorusL2 :=
  separableSpace_unitTorusL2
variable {K : ℝ} {V : ℝ → Ω → Op} {M : Ω → Op} {E : Set Ω}

/-! The symmetrized physical symbol, including the resonant mean
term and the full differentiated covariance. -/

variable {U : Ω → Op}
open TwoLoop.Return.Difference.Fourth (even even_apply)

def paired (μ : Measure Ω) (Y : Channels Ω) :=
  even (fun k => (avg μ (Y k k).tangent).re)

def force (μ : Measure Ω) (a : RealAxis.HeatSymbol) (t : ℝ) (Y : Channels Ω) :=
  even (fun k => (∑' l, coeff a t l * meanSource μ Y k l).re)

theorem Equation.paired_deriv {Y : ℝ → Channels Ω} {A : Ω → ℝ}
    (h : Equation μ a t A Y) (hb : Balanced μ (Y t)) (k : I) :
    HasDerivAt (fun s => paired μ (Y s) k) (force μ a t (Y t) k) t := by
  have he (l : I) := Complex.reCLM.hasFDerivAt.comp_hasDerivAt t (h.diagonal hb l).derivative
  exact ((he k).add (he (-k))).div_const 2

theorem Version.signal {X Y : Channels Ω} (h : Version μ X Y) :
    paired μ X = paired μ Y := by
  refine congrArg even (funext fun k => ?_)
  exact congrArg Complex.re (same_avg (h k k).right)

theorem Version.generator {X Y : Channels Ω} (h : Version μ X Y) :
    force μ a t X = force μ a t Y := by
  refine congrArg even (funext fun k => congrArg Complex.re (tsum_congr fun l => ?_))
  rw [meanSource,meanSource,(h k l).second (h l k),
    same_avg (h k k).left,same_avg (h k k).right]

theorem Version.balance {X Y : Channels Ω} (h : Version μ X Y)
    (hx : Balanced μ X) : Balanced μ Y :=
  ⟨fun i j he => (same_avg (h i j).left).symm.trans (hx.one i j he),
   fun i j l r he => (same_pair (h i j).left (h l r).left).symm.trans (hx.two i j l r he),
   fun i j l r p q he => (same_triple (h i j).left (h l r).left (h p q).left).symm.trans
      (hx.three i j l r p q he)⟩

theorem Active.paired_deriv [IsFiniteMeasure μ] {v : State}
    (h : Active a t U) (he : MeasurableSet E) (hi : Integrable M (μ.restrict E))
    (hb : Balanced μ (readings a U v E M t)) (k : I) :
    HasDerivAt (fun s => paired μ (readings a U v E M s) k)
      (force μ a t (readings a U v E M t) k) t := by
  obtain ⟨_,_,hY,hy⟩ := h.representative v he hi
  rw [(hy t).generator]
  exact (hY.paired_deriv ((hy t).balance hb) k).congr_of_eventuallyEq
    (.of_forall fun s => congrFun (hy s).signal k)


end Critical.Tangent.Cubic
