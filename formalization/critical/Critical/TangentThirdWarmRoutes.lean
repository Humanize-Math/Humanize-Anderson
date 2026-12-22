import Critical.TangentThirdWarmMode
import Critical.TangentThirdSplit


noncomputable section
namespace Critical.Tangent.Cubic
open PAM4D FixedMass MeasureTheory Modes Filter Topology
open scoped FixedMass InnerProductSpace ComplexConjugate
local instance ovNextFlowWarmRoutesFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 320000
local notation "I" => PAM4D.Grid 4
variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}
variable {t : ℝ} {a : RealAxis.HeatSymbol}

open Shield.Alarm.Mass (radiusTime multiplier multiplier_pos pos)

variable {V : Channels Ω} {s D g H : ℝ} {k l : I}

theorem Pieces.unsmeared (h : Pieces μ (tile V k l) s D g H (spread s k l)) :
    ‖fourthRoute μ V k l‖ ≤ 3*D*g^3*H*(s*(1+s*frequency k))*(s*(1+s*frequency l)) ∧
    ‖splitRoute μ V k l‖*s^2 ≤ 24*D^2*g^3*H*(s*(1+s*frequency k))*(s*(1+s*frequency l)) := by
  have h₀ : tile V k l (V 0 0) := .inl rfl
  have h₁ : tile V k l (V 0 k) := .inr (.inl rfl)
  have h₂ : tile V k l (V k 0) := .inr (.inr (.inl rfl))
  have h₃ : tile V k l (V 0 l) := .inr (.inr (.inr (.inl rfl)))
  have h₄ : tile V k l (V l 0) := .inr (.inr (.inr (.inr (.inl rfl))))
  have h₅ : tile V k l (V l k) := .inr (.inr (.inr (.inr (.inr (.inl rfl)))))
  have h₆ : tile V k l (V k l) := .inr (.inr (.inr (.inr (.inr (.inr rfl)))))
  constructor
  · have hh := fourth_route_bound (V:=V) k l _
      (h.fourth' _ _ _ _ h₁ h₂ h₃ h₄) (h.fourth' _ _ _ _ h₀ h₂ h₃ h₅)
      (h.fourth' _ _ _ _ h₀ h₁ h₆ h₄)
    exact hh.trans_eq (by unfold spread;ring)
  have add {x y : ℂ} {a b : ℝ} (p : ‖x‖ ≤ a) (q : ‖y‖ ≤ b) :
      ‖x+y‖ ≤ a+b := (norm_add_le _ _).trans (add_le_add p q)
  have hh := add (add (h.other h₁ h₂ h₃ h₄) (h.other h₀ h₂ h₃ h₅))
    (h.other h₀ h₁ h₆ h₄)
  rw [splitRoute,third_source,fourthRoute,add_sub_add_comm,add_sub_add_comm]
  exact (mul_le_mul_of_nonneg_right hh (sq_nonneg _)).trans_eq (by unfold spread;ring)


namespace Warm

def Tiles (μ : Measure Ω) (V : Channels Ω) (s D g H : ℝ) : Prop :=
  ∀ k l, Pieces μ (tile (slots s V) k l) s D g H (spread s k l)

theorem undo (s : ℝ) (k l : I) (C R : ℝ) (Z : ℂ)
    (h : ‖((leg s k:ℂ)^2*(leg s l:ℂ)^2)*Z‖*R ≤
      C*(s*(1+s*frequency k))*(s*(1+s*frequency l))) :
    ‖Z‖*R ≤ C*warmWeight s k*warmWeight s l := by
  simp only [norm_mul,norm_pow,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (leg_pos _ _)] at h
  rw [← refund,← refund] at h
  apply le_of_mul_le_mul_left _ (mul_pos (sq_pos_of_pos (leg_pos s k)) (sq_pos_of_pos (leg_pos s l)))
  exact le_trans (le_of_eq (by ring)) (h.trans_eq (by ring))

theorem routes (h : Pieces μ (tile (slots s V) k l) s D g H (spread s k l)) :
    ‖fourthRoute μ V k l‖ ≤ 3*D*g^3*H*warmWeight s k*warmWeight s l ∧
    ‖splitRoute μ V k l‖*s^2 ≤ 24*D^2*g^3*H*warmWeight s k*warmWeight s l := by
  obtain ⟨hf,hs⟩ := h.unsmeared
  rw [one_four] at hf
  rw [one_split] at hs
  rw [← mul_one ‖fourthRoute μ V k l‖]
  exact ⟨undo _ _ _ _ _ _ (by rw [mul_one]; exact hf),undo _ _ _ _ _ _ hs⟩

end Warm

end Critical.Tangent.Cubic
