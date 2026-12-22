import Critical.TransitArcBackScalar
import Critical.TangentFlowWarmDuoMeasure


noncomputable section
namespace Critical.Tangent.Cubic
open PAM4D FixedMass MeasureTheory Modes Filter Topology
open scoped FixedMass InnerProductSpace ComplexConjugate
local instance arcDuoZeroInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 320000
local notation "I" => PAM4D.Grid 4
variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}
variable {t : ℝ} {a : RealAxis.HeatSymbol}

open Shield.Alarm.Mass (radiusTime multiplier multiplier_pos pos)

namespace Warm
set_option synthInstance.maxSize 512
open scoped ENNReal ContinuousMap
local notation "ν" => Measure.prod (volume : Measure UnitTorus) (volume : Measure UnitTorus)
local notation "π₄" => Measure.prod (ν) (ν)
local notation "χ" => compactTorusCharacter 1
variable {U : Tap → Slot Ω} {V : Channels Ω} {C s : ℝ}

theorem line_price [IsFiniteMeasure μ] (h : Line μ U) (hs : 0 < s) (k l : I) :
    s*‖d2 μ (bands U k l) (bands U l k)‖ ≤ charge₂ μ U s := by
  let q (z : Ends × Ends) := z.1.1-z.2.2
  have hw : Continuous (fun z => charWeight s (q z)) := by unfold charWeight q; fun_prop
  have hu := (continuous_duo h h).norm
  rw [line_duo h h]
  refine (mul_le_mul_of_nonneg_left (norm_integral_le_integral_norm _) hs.le).trans ?_
  have he (z : Ends × Ends) : ‖phase k l z.1 * (phase l k z.2 * duo μ U U z)‖ =
      ‖duo μ U U z‖ := by
    rw [← mul_assoc,phase_cross,norm_mul,norm_mul,compactTorusCharacter_norm,
      compactTorusCharacter_norm,one_mul,one_mul]
  simp_rw [he]
  rw [← integral_const_mul]
  exact integral_mono ((continuous_const.mul hu).integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _))
    ((hw.mul hu).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
    (fun z => mul_le_mul_of_nonneg_right (char_weight hs (q z)).1 (norm_nonneg _))

theorem discounted_zero (μ : Measure Ω) (s : ℝ) (V : Channels Ω) (l : I) :
    damping s l * ‖d2 μ (V 0 l) (V l 0)‖ =
      Real.exp (-(s/16))*‖d2 μ (slots s V 0 l) (slots s V l 0)‖ := by
  have hd : damping s l = Real.exp (-(s/16))*(leg s l*leg s l) := by
    rw [damping,matrixSymbol_one,leg,← Real.exp_add,← Real.exp_add]
    change Real.exp (-(s/16)*(1+frequency l)) = _
    congr 1
    ring
  simp only [slots,marked_two,zero,Complex.ofReal_one,mul_one,one_mul,hd,
    norm_mul,Complex.norm_real,Real.norm_of_nonneg (leg_pos _ _).le,mul_assoc]

theorem zero_test [IsFiniteMeasure μ] (h : Line μ U) (hv : bands U = slots (radiusTime t) V)
    (hc : charge₂ μ U (radiusTime t) ≤ radiusTime t*(C/(512*(1+Stay.traceMass)))) :
    Feed.ZeroTest μ t V C := by
  intro l
  let s := radiusTime t
  let A := C/(512*(1+Stay.traceMass))
  have hs : 0 < s := pos t
  have hu := (line_price h hs 0 l).trans hc
  have ha : 0 ≤ A := nonneg_of_mul_nonneg_right
    ((mul_nonneg hs.le (norm_nonneg _)).trans hu) hs
  rw [discounted_zero,← hv]
  refine le_trans (mul_le_mul_of_nonneg_left (mul_le_of_le_one_left (norm_nonneg _)
    (Real.exp_le_one_iff.mpr (by linarith only [pos t]))) hs.le) (hu.trans ?_)
  rw [mul_comm (radiusTime t)]
  exact mul_le_mul_of_nonneg_left (warm_small hs.le _) ha

end Warm
end Critical.Tangent.Cubic
