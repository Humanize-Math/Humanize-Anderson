import Critical.TangentFlowInverse
import Critical.TangentFlowSite


noncomputable section
namespace Critical.Tangent.Cubic
open PAM4D FixedMass MeasureTheory Modes Filter Topology
open scoped FixedMass InnerProductSpace ComplexConjugate
local instance ovNextFlowCutFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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
local instance ovNextSiteCutTop : TopologicalSpace.SeparableSpace UnitTorusL2 :=
  separableSpace_unitTorusL2
variable {K : ℝ} {V : ℝ → Ω → Op} {M : Ω → Op} {E : Set Ω}

def analytic (a : RealAxis.HeatSymbol) (U : Ω → Op) (s : ℝ) (z : Ω) :=
  effectivePotential (green a (radiusTime s)) (-U z)

variable {U : Ω → Op}

structure Active (a : RealAxis.HeatSymbol) (t : ℝ) (U : Ω → Op) : Prop where
  measured : Measurable U
  symm : ∀ z x y, ⟪U z x,y⟫_ℂ = ⟪x,U z y⟫_ℂ
  inv : ∀ z, IsUnit (1 - (-U z)*green a (radiusTime t))
  uniform : ∃ B, 0 ≤ B ∧ ∀ z, ‖analytic a U t z‖ ≤ B

theorem Active.regular (h : Active a t U) :
    ∃ B : ℝ, ∀ᶠ u in 𝓝 t, Ordinary a u B (analytic a U) := by
  obtain ⟨B,hb,hm⟩ := h.uniform
  let G (u : ℝ) := green a (radiusTime u)
  have hc : ContinuousAt G t := (deriv_green a t).continuousAt
  have hp : ∀ᶠ u in 𝓝 t, B * ‖G u-G t‖ < 1/2 :=
    (continuousAt_const.mul (hc.sub continuousAt_const).norm).eventually
      (gt_mem_nhds (by change B * ‖G t-G t‖ < 1/2; norm_num))
  have hg : ∀ᶠ u in 𝓝 t, ‖G u‖ < ‖G t‖+1 :=
    hc.norm.eventually (gt_mem_nhds (by linarith))
  let C := ‖(1:Op)‖+(‖G t‖+1)*(2*B)
  refine ⟨max C (2*B),?_⟩
  filter_upwards [hp,hg] with u hu hf
  have he (z) := near_inverse (F:=G u) (h.inv z) (hm z) hu.le
  refine ⟨le_max_of_le_right (by positivity),fun z =>
    effective_potential_derivative (deriv_green a u) (he z).1,?_,?_,
    fun z => (he z).2.trans (le_max_right _ _),?_⟩
  · intro z
    apply effective_symmetric (he z).1
    · intro x y
      rw [ContinuousLinearMap.neg_apply,ContinuousLinearMap.neg_apply,inner_neg_left,
        inner_neg_right,h.symm]
    exact fun x y => a.sym_short _ x y
  · intro j
    exact ((measurable_effectivePotential_of_operator (G u)).comp
      (continuous_neg.measurable.comp h.measured)).apply_continuousLinearMap (e j)
  intro z
  exact (norm_add_le _ _).trans ((add_le_add le_rfl ((norm_mul_le _ _).trans
    (mul_le_mul hf.le (he z).2 (norm_nonneg _) (by positivity)))).trans
      (le_max_left _ _))


end Critical.Tangent.Cubic
