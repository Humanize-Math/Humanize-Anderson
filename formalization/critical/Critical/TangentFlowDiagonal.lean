import Critical.TangentFlowEquation


noncomputable section
namespace Critical.Tangent.Cubic
open PAM4D FixedMass MeasureTheory Modes Filter Topology
open scoped FixedMass InnerProductSpace ComplexConjugate
local instance ovNextFlowDiagonalFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 320000
local notation "I" => PAM4D.Grid 4
variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}
variable {t : ℝ} {a : RealAxis.HeatSymbol}

open Shield.Alarm.Mass (radiusTime multiplier multiplier_pos pos)

/-! On a nonzero external mode both disconnected terms in the derivative
of the mean are supported at one internal frequency. No stationarity is
needed for the marked entry itself. -/

variable {A : Ω → ℝ} {W : ℝ → Channels Ω}
def meanSource (μ : Measure Ω) (V : Channels Ω) (k l : I) : ℂ :=
  d2 μ (V k l) (V l k) +
    if l = k then 2 * avg μ (V k k).value * avg μ (V k k).tangent else 0

theorem Equation.diagonal (h : Equation μ a t A W) (hb : Balanced μ (W t))
    (k : I) :
    Trace a t (fun s => avg μ (W s k k).tangent) (meanSource μ (W t) k) := by
  refine ((h.rows k k).tangent.mean (h.rows k k).mark).congr ?_
  intro l
  have ha := (h.rows k k).mark
  have h₁ := ((h.rows k l).tangent.value.mul (h.rows l k).value.value).integrable
    (μ:=μ) (by simpa using ha)
  have h₂ := ((h.rows k l).value.value.mul (h.rows l k).tangent.value).integrable
    (μ:=μ) (by simpa using ha)
  simp only [Slot.chain,avg_add h₁ h₂,meanSource,d2,pair]
  by_cases hl : l = k
  · subst l
    rw [if_pos rfl]
    ring
  simp [hl,hb.one k l (Ne.symm hl),hb.one l k hl]

theorem Equation.mean (h : Equation μ a t A W) (hb : Balanced μ (W t))
    (k : I) :
    HasDerivAt (fun s => avg μ (W s k k).tangent)
      ((∑' l, coeff a t l * d2 μ (W t k l) (W t l k)) +
        coeff a t k * (2 * avg μ (W t k k).value * avg μ (W t k k).tangent)) t := by
  have he := h.diagonal hb k
  have hs : HasSum (fun l : I => coeff a t l *
      if l = k then 2 * avg μ (W t k k).value * avg μ (W t k k).tangent else 0)
      (coeff a t k * (2 * avg μ (W t k k).value * avg μ (W t k k).tangent)) := by
    refine (hasSum_ite_eq k
      (coeff a t k * (2 * avg μ (W t k k).value * avg μ (W t k k).tangent))).congr_fun ?_
    intro l
    by_cases hl : l = k
    · subst l
      simp
    simp [hl]
  have hr := he.series.sub hs
  simp only [meanSource,mul_add,add_sub_cancel_right] at hr
  rw [hr.tsum_eq,sub_add_cancel]
  exact he.diff.hasDerivAt


end Critical.Tangent.Cubic
