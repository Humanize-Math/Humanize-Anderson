import Critical.TransitArcSourceCost

noncomputable section
namespace Critical.Tangent.Cubic.Feed
open PAM4D FixedMass MeasureTheory Modes Filter Topology
open scoped FixedMass InnerProductSpace ComplexConjugate
set_option maxHeartbeats 320000
local notation "I" => PAM4D.Grid 4
variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}
variable {t : ℝ} {a : RealAxis.HeatSymbol} {V : Channels Ω}

open Shield.Alarm.Mass (radiusTime multiplier multiplier_pos pos)

def Z (μ : Measure Ω) (V : Channels Ω) (k : I) := avg μ (V k k).value

def B (μ : Measure Ω) (V : Channels Ω) (k : I) := avg μ (V k k).tangent

def P (μ : Measure Ω) (a : RealAxis.HeatSymbol) (t : ℝ) (V : Channels Ω) (k : I) :=
  coeff a t k * Z μ V k

def C (μ : Measure Ω) (V : Channels Ω) (l : I) := pair μ (V 0 l).value (V l 0).value

def center (μ : Measure Ω) (a : RealAxis.HeatSymbol) (t : ℝ) (V : Channels Ω) :=
  ∑' l, coeff a t l * C μ V l

structure ZeroFlow (μ : Measure Ω) (a : RealAxis.HeatSymbol) (t : ℝ) (W : ℝ → Channels Ω) : Prop where
  series : Summable (fun l => coeff a t l * C μ (W t) l)
  deriv : HasDerivAt (fun s => Z μ (W s) 0)
    (center μ a t (W t) + P μ a t (W t) 0 * Z μ (W t) 0) t

variable [IsFiniteMeasure μ]

theorem zero_of_equation {A : Ω → ℝ} {W : ℝ → Channels Ω}
    (h : Equation μ a t A W) (hb : Balanced μ (W t)) : ZeroFlow μ a t W := by
  have he := (h.rows 0 0).value.mean (μ:=μ) (integrable_const (1:ℝ))
  have hc : HasSum (fun l => coeff a t l * C μ (W t) l)
      (deriv (fun s => Z μ (W s) 0) t - P μ a t (W t) 0 * Z μ (W t) 0) := by
    refine (he.series.sub (hasSum_ite_eq 0 (P μ a t (W t) 0 * Z μ (W t) 0))).congr_fun ?_
    intro l
    by_cases hl : l = 0
    · subst l
      simp only [Slot.chain,C,pair,if_true,P,Z]
      ring
    simp [C,pair,Slot.chain,hl,hb.one l 0 hl]
  refine ⟨hc.summable,?_⟩
  rw [center,hc.tsum_eq,sub_add_cancel]
  exact he.diff.hasDerivAt

theorem zero_of_active {U M : Ω → UnitTorusOperator} {v : Trajectory.Body}
    {E : Set Ω} (h : Active a t U) (he : MeasurableSet E) (hi : Integrable M (μ.restrict E))
    (hb : Balanced μ (readings a U v E M t)) : ZeroFlow μ a t (readings a U v E M) := by
  obtain ⟨_,W,hY,hy⟩ := h.representative v he hi
  have hw := zero_of_equation hY ((hy t).balance hb)
  have hz (s) : Z μ (readings a U v E M s) 0 = Z μ (W s) 0 :=
    same_avg (hy s 0 0).left
  have hc : C μ (readings a U v E M t) = C μ (W t) :=
    funext fun l => same_pair (hy t 0 l).left (hy t l 0).left
  constructor
  · rw [hc]
    exact hw.series
  rw [center,hc,P,hz]
  exact hw.deriv.congr_of_eventuallyEq (.of_forall hz)

end Critical.Tangent.Cubic.Feed
