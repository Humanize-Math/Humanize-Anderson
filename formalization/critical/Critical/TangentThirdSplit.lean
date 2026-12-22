import Critical.TangentThirdPieces


noncomputable section
namespace Critical.Tangent.Cubic
open PAM4D FixedMass MeasureTheory Modes Filter Topology
open scoped FixedMass InnerProductSpace ComplexConjugate
local instance ovNextSplitFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 320000
local notation "I" => PAM4D.Grid 4
variable {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω)
variable {s t C M r : ℝ}

open Shield.Alarm.Mass (radiusTime multiplier multiplier_pos pos)

variable {μ} {D g H R : ℝ} {S : Slot Ω → Prop} {V : Channels Ω}

def tile (V : Channels Ω) (k l : I) (X : Slot Ω) : Prop :=
  X = V 0 0 ∨ X = V 0 k ∨ X = V k 0 ∨ X = V 0 l ∨ X = V l 0 ∨ X = V l k ∨ X = V k l

def spread (s : ℝ) (k l : I) := (1+s*frequency k)*(1+s*frequency l)

theorem spread_weight (hs : 0 ≤ s) (k l : I) :
    spread s k l*s^2 ≤ Cubic.weight s k * Cubic.weight s l := by
  have hn : 0 ≤ frequency l := squareSum_nonneg _
  refine le_trans (le_of_eq ?_) (mul_le_mul (warm_le hs k) (warm_le hs l)
    (by positivity) (hs.trans (warm_small hs k)))
  unfold spread
  ring

theorem Pieces.routes {k l : I} (h : Pieces μ (tile V k l) s D g H (spread s k l)) :
    ‖fourthRoute μ V k l‖ ≤ 3*D*g^3*H*Cubic.weight s k * Cubic.weight s l ∧
    ‖splitRoute μ V k l‖*s^2 ≤ 24*D^2*g^3*H*Cubic.weight s k * Cubic.weight s l := by
  have hp := spread_weight h.positive.le k l
  have hD := h.constant
  have hg := h.coupling
  have hH := h.tangent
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
    refine hh.trans ((le_of_eq ?_).trans
      ((mul_le_mul_of_nonneg_left hp (by positivity : 0 ≤ 3*D*g^3*H)).trans_eq ?_))
    · ring
    ring
  have add {x y : ℂ} {a b : ℝ} (p : ‖x‖ ≤ a) (q : ‖y‖ ≤ b) :
      ‖x+y‖ ≤ a+b := (norm_add_le _ _).trans (add_le_add p q)
  have hh := add (add (h.other h₁ h₂ h₃ h₄) (h.other h₀ h₂ h₃ h₅))
    (h.other h₀ h₁ h₆ h₄)
  rw [splitRoute,third_source,fourthRoute,add_sub_add_comm,add_sub_add_comm]
  refine (mul_le_mul_of_nonneg_right hh (sq_nonneg _)).trans ((le_of_eq ?_).trans
    ((mul_le_mul_of_nonneg_left hp (by positivity : 0 ≤ 24*D^2*g^3*H)).trans_eq ?_))
  · ring
  ring

def loopCost (D : ℝ) := 384*Stay.traceMass*D + 576*D^2

theorem Balanced.price (h : Balanced μ V)
    (hp : ∀ k l, Pieces μ (tile V k l) (radiusTime t) D g H (spread (radiusTime t) k l))
    (a : RealAxis.HeatSymbol) :
    Price (radiusTime t) (loopCost D*g^3*H) (transport μ a t V) := by
  have hx := hp 0 0
  have hd := hx.constant
  have hg := hx.coupling
  have hh := hx.tangent
  refine (h.transport_price (by positivity : 0 ≤ 24*D^2*g^3*H)
    (by positivity : 0 ≤ 3*D*g^3*H)
    (fun k l => (hp k l).routes.1) (fun k l _ => (hp k l).routes.2) a).weaken
    (le_of_eq ?_)
  unfold loopCost
  ring

end Critical.Tangent.Cubic
