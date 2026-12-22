import Critical.TransitArcLoopSquare
noncomputable section
namespace Critical.Tangent.Cubic.Feed
open PAM4D FixedMass MeasureTheory Modes Filter Topology
open scoped FixedMass InnerProductSpace ComplexConjugate
set_option maxHeartbeats 320000
local notation "I" => PAM4D.Grid 4
variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}
variable {t : ℝ} {a : RealAxis.HeatSymbol} {V : Channels Ω}

open Shield.Alarm.Mass (radiusTime multiplier multiplier_pos pos)




open Warm (shade shade_pos shade_weight veil veil_pos anySlot slots all_routes)
variable {D g H : ℝ}
local notation "s" => radiusTime t

theorem connector_shade (a : RealAxis.HeatSymbol) (t : ℝ) (i : I) :
    ‖coeff a t i‖ ≤ 8*radiusTime t * shade (radiusTime t) i := by
  apply le_of_mul_le_mul_right _ (pos t)
  refine (mul_le_mul_of_nonneg_left (shade_weight (pos t).le i) (norm_nonneg _)).trans ?_
  rw [mul_left_comm,mul_comm (shade _ _)]
  exact (mul_le_mul_of_nonneg_right (connector_lump a t i) (shade_pos _ _).le).trans_eq (by ring)

def routeCost (D g H : ℝ) := 128*Stay.traceMass*(D*g^3*H) + 32*(8*D^2*g^3*H)

theorem route_entry (h : Cubic.Pieces μ (anySlot (slots (s) V)) (s) D g H 1)
    (hb : Balanced μ V) (a : RealAxis.HeatSymbol) (k l j i : I) :
    veil (s) k l j * ‖coeff a t i * route μ V k l j i‖ ≤
      ‖coeff a t i‖ * weight (s) i * (D*g^3*H*s) +
        (if i ∈ poles k l j then 8*s*(8*D^2*g^3*H) else 0) := by
  have ht := pos t
  have hd := h.constant
  have hg := h.coupling
  have hh := h.tangent
  let Z := veil (s) k l j
  have hz : 0 < Z := veil_pos _ _ _ _
  obtain ⟨h₁,h₂⟩ := all_routes h k l j i
  have hu := shade_pos (s) i
  have hv : Z * ‖route₄ μ V k l j i‖ ≤ weight (s) i * (D*g^3*H*s) := by
    apply le_of_mul_le_mul_left _ hu
    refine le_trans (le_of_eq ?_) (h₁.trans ?_)
    · unfold Z; ring
    rw [← mul_assoc]
    exact le_trans (le_of_eq (by ring))
      (mul_le_mul_of_nonneg_right (shade_weight ht.le i) (by positivity : 0 ≤ D*g^3*H*s))
  rw [norm_mul,mul_left_comm]
  have h₃ := mul_le_mul_of_nonneg_left hv (norm_nonneg (coeff a t i))
  rw [← mul_assoc ‖coeff a t i‖ (weight _ _)] at h₃
  by_cases hi : i ∈ poles k l j
  · rw [if_pos hi]
    refine le_trans ?_ (add_le_add h₃ (le_refl _))
    let B := 8*D^2*g^3*H
    have hw := mul_le_mul (connector_shade a t i)
      (show Z * ‖route μ V k l j i - route₄ μ V k l j i‖ ≤ B/shade (s) i by
        rw [le_div_iff₀ hu,mul_right_comm]; exact h₂)
      (by positivity) (by positivity)
    rw [mul_assoc (8*s),mul_div_cancel₀ _ hu.ne'] at hw
    have hn := mul_le_mul_of_nonneg_left
      (show ‖route μ V k l j i‖ ≤ ‖route μ V k l j i - route₄ μ V k l j i‖ + ‖route₄ μ V k l j i‖ by
        simpa only [sub_add_cancel] using norm_add_le
          (route μ V k l j i - route₄ μ V k l j i) (route₄ μ V k l j i))
      (mul_nonneg (norm_nonneg (coeff a t i)) hz.le)
    dsimp only [Z,B] at hn hw
    linarith only [hn,hw]
  rw [if_neg hi,add_zero,route_off hb hi]
  exact h₃

end Critical.Tangent.Cubic.Feed
