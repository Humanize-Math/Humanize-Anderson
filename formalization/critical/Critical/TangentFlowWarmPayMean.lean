import Critical.TangentFlowWarmCounter


noncomputable section
namespace Critical.Tangent.Cubic
open PAM4D FixedMass MeasureTheory Modes Filter Topology
open scoped FixedMass InnerProductSpace ComplexConjugate
local instance ovNextFlowWarmPayMeanFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 320000
local notation "I" => PAM4D.Grid 4
variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}
variable {t : ℝ} {a : RealAxis.HeatSymbol}

open Shield.Alarm.Mass (radiusTime multiplier multiplier_pos pos)

namespace Warm
open TwoLoop.Return.Difference.Fourth (even even_apply)
variable {s C : ℝ} {D : Channels Ω} {U : Tap → Slot Ω}

theorem restore_mean [IsFiniteMeasure μ] (hs : 0 < s) (hu : s ≤ 1) (h : Line μ U)
    (hv : bands U = slots s D) (hc : amount μ U s ≤ C)
    (hr : ∀ k, ‖avg μ (D k k).tangent‖ ≤ C/s*spread s k k) :
    Variation (paired μ D) s s (4000257*(20480*(2048*C))) := by
  have he := ((density_mean h hc).stencil hs).variation
  change Variation (paired μ (bands U)) s s _ at he
  rw [hv,smooth_slots] at he
  refine restore he hs hu ?_
  intro k
  have hb (l : I) : |(avg μ (D l l).tangent).re| ≤ C/s*(1+s*frequency l)^2 := by
    refine (Complex.abs_re_le_norm _).trans ((hr l).trans_eq ?_)
    rw [sq];rfl
  have hh := hb (-k)
  rw [opposite_frequency] at hh
  have hn : 0 ≤ C := by linarith only [he.positive]
  rw [paired,even_apply,abs_div,abs_of_pos (show (0:ℝ) < 2 by norm_num)]
  refine (div_le_iff₀ (by norm_num : (0:ℝ) < 2)).mpr ((abs_add_le _ _).trans ?_)
  refine (add_le_add (hb k) hh).trans ?_
  rw [← two_mul,mul_comm _ (2:ℝ)]
  gcongr;linarith

theorem restore_switch [IsProbabilityMeasure μ] {V Z : Channels Ω}
    {A J g H : ℝ} {F : Set Ω}
    (h : Guard μ F V Z D t A H)
    (hu : radiusTime t ≤ 1) (hj : Real.exp (-A) ≤ J)
    (hg : Real.exp (-A) ≤ g^3) (h₁ : g ≤ 1) (hh : 0 ≤ H)
    (hC : 1 ≤ C) (hU : Line μ U)
    (hv : bands U = slots (radiusTime t) D)
    (hc : amount μ U (radiusTime t) ≤ J*(C*g*H)/8000514)
    (hr : ∀ k, ‖avg μ (D k k).tangent‖ ≤ J*(C*g*H)/8000514/(radiusTime t)
      *spread (radiusTime t) k k) :
    Variation (paired μ Z - paired μ V) (radiusTime t) (radiusTime t)
      (20480*(2048*(J*(C*g*H)))) := by
  rw [h.signal]
  have hw := restore_mean (pos _) hu hU hv hc hr
  have he := h.price hu hh hg h₁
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
