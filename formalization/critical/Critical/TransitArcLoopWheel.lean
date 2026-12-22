import Critical.TransitArcLoopLines
import Critical.TransitArcSourceHeat
noncomputable section
namespace Critical.Tangent.Cubic
open PAM4D FixedMass MeasureTheory Modes Filter Topology
open scoped FixedMass InnerProductSpace ComplexConjugate
local instance arcLoopWheelInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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


theorem wheel_discount (hs : 0 ≤ s) (k : I) : damping s k ≤ leg s k * leg s k := by
  rw [damping,matrixSymbol_one,leg,← Real.exp_add,Real.exp_le_exp]
  change -(s/16)*(1+frequency k) ≤ _
  linarith only [hs]

open Feed (wheel rotation triangle)

theorem Costs.triangle_bound [IsFiniteMeasure μ] (h : Costs μ U s D g H)
    (hu : Line μ U) (hv : bands U = slots s V) (hs : 0 < s) (hd : 0 ≤ D) (hg : 0 ≤ g)
    (k l j : I) :
    (leg s k * leg s k) * (leg s l * leg s l) * (leg s j * leg s j) *
      ‖triangle μ V k l j‖ ≤ D*g^3*s := by
  have he : ‖triple μ (bands U l k).value (bands U k j).value (bands U j l).value‖ ≤ D*g^3*s :=
    read_bound (by positivity) ((hu.ordinary₃ hu hu (l,k) (k,j) (j,l)).trans h.third)
  simp only [hv,slots,scale,three,norm_mul,Complex.norm_real,Real.norm_of_nonneg (leg_pos _ _).le] at he
  refine le_trans (le_of_eq ?_) he
  unfold triangle
  ring

theorem Costs.wheel_bound [IsFiniteMeasure μ] (h : Costs μ U s D g H)
    (hu : Line μ U) (hv : bands U = slots s V) (hs : 0 < s) (hd : 0 ≤ D) (hg : 0 ≤ g)
    (l j : I) :
    damping s j * (damping s l * ‖wheel (triangle μ V) 0 l j‖) ≤ 2*(D*g^3)*weight s j := by
  have h₀ := h.triangle_bound hu hv hs hd hg 0 l j
  have h₁ := h.triangle_bound hu hv hs hd hg l 0 j
  simp only [zero,one_mul,mul_one] at h₀ h₁
  rw [← mul_assoc,mul_comm (damping s j)]
  have he := mul_le_mul (wheel_discount hs.le l) (wheel_discount hs.le j)
    (damping_pos _ _).le (mul_self_nonneg _)
  refine (mul_le_mul he (norm_add_le _ _) (norm_nonneg _)
    (mul_nonneg (mul_self_nonneg _) (mul_self_nonneg _))).trans ?_
  rw [mul_add]
  exact (add_le_add h₀ h₁).trans (le_trans (le_of_eq (by ring))
    (mul_le_mul_of_nonneg_left (warm_small hs.le j) (by positivity : 0 ≤ 2*(D*g^3))))

end Warm

namespace Feed

theorem rotation_bound {F : I → I → I → ℂ} {k l : I} {D : ℝ} (hd : 0 ≤ D)
    (hf : ∀ j, damping (radiusTime t) j *
      (damping (radiusTime t) l * ‖wheel F k l j‖) ≤ D*weight (radiusTime t) j) :
    damping (radiusTime t) l * ‖rotation a t F k l‖ ≤ 128*Stay.traceMass*D := by
  by_cases hh : Summable (fun j => coeff a t j * wheel F k l j)
  · have he := hh.hasSum.mul_left (damping (radiusTime t) l : ℂ)
    simp only [mul_left_comm (↑(damping (radiusTime t) l)) (coeff _ _ _)] at he
    have hu := trace_bound hd he (fun j => by
      rw [norm_mul,Complex.norm_real,Real.norm_of_nonneg (damping_pos _ _).le]
      exact hf j)
    rw [norm_mul,Complex.norm_real,Real.norm_of_nonneg (damping_pos _ _).le] at hu
    exact hu
  rw [rotation,tsum_eq_zero_of_not_summable hh,norm_zero,mul_zero]
  have hm := Stay.traceMass_nonneg
  positivity

end Feed
end Critical.Tangent.Cubic
