import Critical.TransitArcLoopMean
import Critical.TransitArcLoopLimits
import Critical.TransitArcDuoZero

noncomputable section
namespace Critical.Tangent.Cubic
open PAM4D FixedMass MeasureTheory Modes Filter Topology
open scoped FixedMass InnerProductSpace ComplexConjugate
local instance arcLoopPlainInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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


variable {D g H : ℝ}



theorem Costs.tangent_zero [IsFiniteMeasure μ] (h : Costs μ U s D g H) (hu : Line μ U)
    (hv : bands U = slots s V) (hs : 0 < s) (hd : 0 ≤ D) (hg : 0 ≤ g) (hh : 0 ≤ H) (l : I) :
    damping s l * ‖Feed.marked μ V 0 l‖ ≤ D*g*H := by
  have he : ‖d2 μ (bands U 0 l) (bands U l 0)‖ ≤ D*g*H :=
    read_bound (by positivity) ((hu.couple hu (0,l) (l,0)).trans h.second')
  rw [Feed.marked,discounted_zero,← hv]
  exact (mul_le_of_le_one_left (norm_nonneg _)
    (Real.exp_le_one_iff.mpr (by linarith only [hs]))).trans he

open Feed (Wide duoScale)
variable {N σ : ℝ}

theorem Costs.small_lines [IsFiniteMeasure μ]
    (h : Costs μ U (radiusTime t) (allowanceScale N) (1/Real.sqrt N) (duoScale N σ))
    (hu : Line μ U) (hv : bands U = slots (radiusTime t) V)
    (hn : Wide N) (hs : 0 ≤ σ) (a : RealAxis.HeatSymbol) (k l : I) :
    let R := Origin.root N
    ‖Feed.P μ a t V k + Feed.P μ a t V l‖ ≤ 1/8 ∧
    damping (radiusTime t) l * ‖Feed.C μ V l‖ ≤ 1/R^99 ∧
    damping (radiusTime t) l * ‖Feed.marked μ V 0 l‖ ≤ σ/R^39 := by
  intro R
  have hp := zero_lt_one.trans_le hn.1
  have hr : 1 ≤ R := by unfold R;linarith only [hn.2.1]
  have hr' := zero_lt_one.trans_le hr
  have hd : 0 ≤ allowanceScale N := by unfold allowanceScale;positivity
  have hg : 0 ≤ 1/Real.sqrt N := by positivity
  have hh : 0 ≤ duoScale N σ := mul_nonneg (by positivity) hs
  have he (v) := (h.diagonal hu hv hd hg hh a v).1.trans
    (mul_le_mul_of_nonneg_left hn.external.1 zero_le_two)
  refine ⟨(norm_add_le _ _).trans ((add_le_add (he k) (he l)).trans ?_),
    (h.plain_zero hu hv (pos _) hd l).trans hn.external.2,
    (h.tangent_zero hu hv (pos _) hd hg hh l).trans ?_⟩
  · have hx : 32 ≤ R^49 :=
      (show 32 ≤ R by unfold R; linarith only [hn.2.1]).trans (le_self_pow₀ hr (by decide))
    have hb := one_div_le_one_div_of_le (by norm_num : (0:ℝ) < 32) hx
    change 2*(1/R^49) + 2*(1/R^49) ≤ 1/8
    linarith only [hb]
  refine (mul_le_mul_of_nonneg_right hn.external.1 hh).trans_eq ?_
  change 1/R^49*(R^10*σ) = σ/R^39
  field_simp
  ring

end Warm
end Critical.Tangent.Cubic
