import Critical.TransitArcLoopUndo
import Critical.TransitArcLoopSecond
noncomputable section
namespace Critical.Tangent.Cubic
open PAM4D FixedMass MeasureTheory Modes Filter Topology
open scoped FixedMass InnerProductSpace ComplexConjugate
local instance arcLoopUnheatInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 320000
local notation "I" => PAM4D.Grid 4
variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}
variable {t : ℝ} {a : RealAxis.HeatSymbol}

open Shield.Alarm.Mass (radiusTime multiplier multiplier_pos pos)

namespace Warm
open scoped ENNReal ContinuousMap
local notation "ν" => Measure.prod (volume : Measure UnitTorus) (volume : Measure UnitTorus)


variable {U : Tap → Slot Ω} {s D g H : ℝ} {V : Channels Ω}




theorem marked_smoothed (μ : Measure Ω) (V : Channels Ω) (s : ℝ) (k l : I) :
    Feed.marked μ (slots s V) k l =
      (shade s k:ℂ) * (shade s l:ℂ) * Feed.marked μ V k l := by
  simp only [Feed.marked,slots,marked_two,shade,Complex.ofReal_pow]
  ring

theorem undo_pair {k l : I} {A B : ℝ}
    (hs : 0 ≤ s) (hu : s ≤ 1/16) (hk : frequency k ≤ 128)
    (h₀ : ‖Feed.marked μ (slots s V) 0 l‖ ≤ A)
    (hd : ‖angular (fun i => Feed.marked μ (slots s V) i l) k‖ ≤ B) :
    damping s l * ‖angular (fun i => Feed.marked μ V i l) k‖ ≤
      2 * (B + 2 * (8*s)*A) := by
  have he : shade s (-k) = shade s k := by
    simp [shade,leg,frequency,gridPoint]
  have hz : shade s 0 = 1 := by rw [shade,zero,one_pow]
  have ha :
      (shade s k:ℂ) * ((shade s l:ℂ) *
        angular (fun i => Feed.marked μ V i l) k) =
        angular (fun i => Feed.marked μ (slots s V) i l) k +
          2 * (↑(1-shade s k : ℝ):ℂ) * Feed.marked μ (slots s V) 0 l := by
    simp only [angular,marked_smoothed,he,hz,Complex.ofReal_one,Complex.ofReal_sub]
    ring
  obtain ⟨hl,hr⟩ := shade_low hs hu hk
  have hb : ‖2 * (↑(1-shade s k : ℝ):ℂ) * Feed.marked μ (slots s V) 0 l‖ ≤ 2*(8*s)*A := by
    rw [norm_mul,norm_mul,Complex.norm_ofNat,Complex.norm_real,
      Real.norm_of_nonneg (sub_nonneg.mpr (shade_le hs k))]
    exact mul_le_mul (mul_le_mul_of_nonneg_left hr zero_le_two) h₀ (norm_nonneg _) (by positivity)
  have hc := (norm_add_le _ _).trans (add_le_add hd hb)
  rw [← ha,norm_mul,norm_mul,Complex.norm_real,
    Complex.norm_real,Real.norm_of_nonneg (shade_pos _ _).le,
    Real.norm_of_nonneg (shade_pos _ _).le] at hc
  have hi (i) : damping s i ≤ shade s i := by rw [shade,sq];exact wheel_discount hs i
  have hm := mul_le_mul hl
    (mul_le_mul_of_nonneg_right (hi l) (norm_nonneg (angular (fun i => Feed.marked μ V i l) k)))
    (mul_nonneg (damping_pos _ _).le (norm_nonneg _)) (shade_pos _ _).le
  linarith only [hm.trans hc]

end Warm
end Critical.Tangent.Cubic
