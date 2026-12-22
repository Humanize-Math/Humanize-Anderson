import Critical.TangentFlowStencilHeat
import Critical.TangentFlowSourceMean


noncomputable section
namespace Critical.Tangent.Cubic
open PAM4D FixedMass MeasureTheory Modes Filter Topology
open scoped FixedMass InnerProductSpace ComplexConjugate
local instance ovNextFlowStencilForceFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 320000
local notation "I" => PAM4D.Grid 4
variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}
variable {t : ℝ} {a : RealAxis.HeatSymbol}

open Shield.Alarm.Mass (radiusTime multiplier multiplier_pos pos)

open Match (project tensor indices)
open TwoLoop.Return.Difference.Fourth
open Set
local notation "F" => (I → ℝ)
variable {f g : F} {U : ℝ → F} {A B C D s : ℝ}

/-! The connected source requires a two-entry test at fixed internal
frequency. The disconnected source requires one product, restricted
to equal frequencies by stationarity of the unmarked entry. -/

local notation "Op" => UnitTorusOperator
variable {V : Channels Ω}

theorem Active.sources [IsFiniteMeasure μ] {U M : Ω → Op} {v : Trajectory.Body}
    {E : Set Ω} (h : Active a t U) (he : MeasurableSet E) (hi : Integrable M (μ.restrict E))
    (hb : Balanced μ (readings a U v E M t)) (k : I) :
    Summable (fun l => coeff a t l * meanSource μ (readings a U v E M t) k l) := by
  obtain ⟨_,_,hY,hy⟩ := h.representative v he hi
  refine (hY.diagonal ((hy t).balance hb) k).series.summable.congr fun l => ?_
  rw [meanSource,meanSource,(hy t k l).second (hy t l k),
    same_avg (hy t k k).left,same_avg (hy t k k).right]


def disconnected (μ : Measure Ω) (a : RealAxis.HeatSymbol) (t : ℝ)
    (V : Channels Ω) (k : I) :=
  coeff a t k * (2 * avg μ (V k k).value * avg μ (V k k).tangent)

structure PairCosts (μ : Measure Ω) (a : RealAxis.HeatSymbol) (t : ℝ)
    (V : Channels Ω) (D : ℝ) : Prop where
  positive : 0 ≤ D
  single : Stencil (radiusTime t) D (fun k => (disconnected μ a t V k).re)
  double : ∀ l, Stencil (radiusTime t) (D * weight (radiusTime t) l)
    (fun k => damping (radiusTime t) l * (d2 μ (V k l) (V l k)).re)

def pairCost (D : ℝ) := 20480*(128*Stay.traceMass*D + D)

theorem PairCosts.variation (h : PairCosts μ a t V D)
    (hs : ∀ k, Summable (fun l => coeff a t l * meanSource μ V k l)) :
    Variation (force μ a t V) (radiusTime t) (radiusTime t) (pairCost D) := by
  let Y k l := d2 μ (V k l) (V l k)
  have he (k : I) :
      HasSum (fun l => coeff a t l * Y k l)
        ((∑' l, coeff a t l * meanSource μ V k l) - disconnected μ a t V k) := by
    refine ((hs k).hasSum.sub (hasSum_ite_eq k (disconnected μ a t V k))).congr_fun ?_
    intro l
    by_cases hl : l = k
    · subst l
      simp only [meanSource,disconnected,if_true,mul_add,add_sub_cancel_right,Y]
    simp [meanSource,Y,hl]
  let Z k := (∑' l, coeff a t l * Y k l).re
  have hh : Stencil (radiusTime t) (128*Stay.traceMass*D) Z :=
    Stencil.contracted (a:=a) (Y:=Y) h.positive h.double (fun k => (he k).summable)
  have hf : force μ a t V = even (Z + fun k => (disconnected μ a t V k).re) := by
    refine congrArg even (funext fun k => ?_)
    rw [Pi.add_apply,show Z k = _ from congrArg Complex.re (he k).tsum_eq,
      Complex.sub_re,sub_add_cancel]
  rw [hf]
  exact (hh.add h.single (pos t).le).variation

end Critical.Tangent.Cubic
