import Critical.TangentThirdWarmMode


noncomputable section
namespace Critical.Tangent.Cubic
open PAM4D FixedMass MeasureTheory Modes Filter Topology
open scoped FixedMass InnerProductSpace ComplexConjugate
local instance ovNextFlowWarmSwitchFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 320000
local notation "I" => PAM4D.Grid 4
variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}
variable {t : ℝ} {a : RealAxis.HeatSymbol}

open Shield.Alarm.Mass (radiusTime multiplier multiplier_pos pos)

namespace Warm
variable {U V D : Channels Ω} {J s g H : ℝ}

structure Targets (μ : Measure Ω) (U V D : Channels Ω) (g H s J : ℝ) : Prop where
  pair₁ : ‖d2 μ (D 0 0) (V 0 0)‖ ≤ J*g^3*H/4
  pair₂ : ‖d2 μ (D 0 0) (U 0 0)‖ ≤ J*g^3*H/4
  term₁ : ∀ k, ‖d3 μ (D 0 0) (V 0 k) (V k 0)‖ ≤
    J*g^3*H * warmWeight s k/6
  term₂ : ∀ k, ‖d3 μ (D 0 k) (U 0 0) (V k 0)‖ ≤
    J*g^3*H * warmWeight s k/6
  term₃ : ∀ k, ‖d3 μ (D k 0) (U 0 0) (U 0 k)‖ ≤
    J*g^3*H * warmWeight s k/6


/-- Prices from the spatial kernels carry no frequency loss. -/
structure Spatial (μ : Measure Ω) (U V D : Channels Ω) (g H s J : ℝ) : Prop where
  pair₁ : ‖d2 μ (D 0 0) (V 0 0)‖ ≤ J*g^3*H/4
  pair₂ : ‖d2 μ (D 0 0) (U 0 0)‖ ≤ J*g^3*H/4
  term₁ : ∀ k, ‖d3 μ (D 0 0) (V 0 k) (V k 0)‖ ≤
    J*g^3*H * s/6
  term₂ : ∀ k, ‖d3 μ (D 0 k) (U 0 0) (V k 0)‖ ≤
    J*g^3*H * s/6
  term₃ : ∀ k, ‖d3 μ (D k 0) (U 0 0) (U 0 k)‖ ≤
    J*g^3*H * s/6



theorem undo_leg {Z : ℂ} {B : ℝ} (k : I) (hs : 0 < s) (hb : 0 ≤ B)
    (h : ‖(leg s k:ℂ)^2*Z‖ ≤ B*s/6) :
    ‖Z‖ ≤ B*warmWeight s k/6 := by
  rw [norm_mul,norm_pow,Complex.norm_real,Real.norm_of_nonneg (leg_pos _ _).le] at h
  apply le_of_mul_le_mul_left _ (sq_pos_of_pos (leg_pos s k))
  rw [← mul_div_assoc,mul_left_comm,refund]
  refine h.trans (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
    (le_mul_of_one_le_right hs.le (le_add_of_nonneg_right
      (mul_nonneg hs.le (squareSum_nonneg _)))) hb) (by norm_num))

theorem spatial (h : Spatial μ (slots s U) (slots s V) (slots s D) g H s J) (hs : 0 < s) :
    Targets μ U V D g H s J := by
  obtain ⟨h₀,h₁,h₂,h₃,h₄⟩ := h
  rw [origin,origin] at h₀ h₁
  have hb : 0 ≤ J*g^3*H := by linarith only [(norm_nonneg _).trans h₀]
  refine ⟨h₀,h₁,fun k => undo_leg k hs hb ?_,fun k => undo_leg k hs hb ?_,
    fun k => undo_leg k hs hb ?_⟩
  · have hh := h₂ k
    simp only [slots,marked_three,zero,Complex.ofReal_one,one_mul,mul_one] at hh
    rwa [sq]
  · have hh := h₃ k
    simp only [slots,marked_three,zero,Complex.ofReal_one,one_mul,mul_one] at hh
    rwa [sq]
  have hh := h₄ k
  simp only [slots,marked_three,zero,Complex.ofReal_one,one_mul,mul_one] at hh
  rwa [sq]

end Warm

end Critical.Tangent.Cubic
