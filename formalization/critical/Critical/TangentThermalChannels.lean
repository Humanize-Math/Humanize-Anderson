import Critical.TangentThermalRestore
import Critical.TangentFlowWarmPayMean
import Critical.TangentFlowWarmCounter


noncomputable section
namespace Critical.Tangent.Cubic
open PAM4D FixedMass MeasureTheory Modes Filter Topology
open scoped FixedMass InnerProductSpace ComplexConjugate
local instance thermalChannelsFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 320000
local notation "I" => PAM4D.Grid 4
variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}
variable {t : ℝ} {a : RealAxis.HeatSymbol}

open Shield.Alarm.Mass (radiusTime multiplier multiplier_pos pos)

namespace Warm
open TwoLoop.Return.Difference.Fourth (even even_apply)
variable {s C : ℝ} {D : Channels Ω} {U : Tap → Slot Ω}

theorem switch_thermal [IsProbabilityMeasure μ] {V Z : Channels Ω}
    {A J g H : ℝ} {F : Set Ω}
    (h : Guard μ F V Z D t A H)
    (hu : radiusTime t ≤ 1) (hj : Real.exp (-A) ≤ J)
    (hg : Real.exp (-A) ≤ g^3) (h₁ : g ≤ 1) (hh : 0 ≤ H)
    (hC : 1 ≤ C) (hU : Line μ U)
    (hv : bands U = slots (radiusTime t) D)
    (hc : amount μ U (radiusTime t) ≤ J*(C*g*H)/8000514) :
    ThermalVariation (paired μ Z - paired μ V) (radiusTime t) (radiusTime t)
      (20480*(2048*(J*(C*g*H)))) := by
  rw [h.signal]
  have hm := ((density_mean hU hc).stencil (pos t)).variation
  change Variation (paired μ (bands U)) _ _ _ at hm
  rw [hv,smooth_slots] at hm
  have hw := restore_thermal hm (pos _) hu
  have he := (h.price hu hh hg h₁).thermal (pos _).le
  refine (hw.add he (pos _).le).weaken ?_ (pos _).le
  have hp : 0 ≤ g := by
    by_contra! h₀
    rw [pow_succ] at hg
    exact not_lt_of_ge (mul_nonpos_of_nonneg_of_nonpos (sq_nonneg g) h₀.le)
      ((Real.exp_pos _).trans_le hg)
  have ha := mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (hj.trans (le_mul_of_one_le_right
      ((Real.exp_pos _).le.trans hj) hC)) hp) hh
  have hm := mul_nonneg (mul_nonneg (Real.exp_pos (-A)).le hp) hh
  linarith only [ha,hm]

end Warm

end Critical.Tangent.Cubic


