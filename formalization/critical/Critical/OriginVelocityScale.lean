import Critical.OriginVelocityThin
import Critical.OriginJetScale

noncomputable section
namespace Critical.Shield.Method.Vary.Gauge.Shot
open PAM4D FixedMass MeasureTheory Modes Readout Seed Trajectory.FirstContact
open Tangent Tangent.Match Trajectory.Body TwoLoop.Physical Outer.Modulation
open scoped FixedMass InnerProductSpace ComplexConjugate
local instance ovScale : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 420000
local notation "I" => Grid 4
variable {Z : Type} [MeasurableSpace Z] {δ : ℝ}
local notation "e" => torusOperatorMode 1
local notation "H" => UnitTorusL2
local notation "Op" => UnitTorusOperator
variable {P : ProbabilityMeasure Z} {k : I} {C D r t : ℝ}
variable {x a b : ℝ} {m n l : ℤ}


open Outer.Residual Shield.Alarm.Mass

variable {B J L κ σ ρ τ : ℝ}

theorem variance_scale (hx : 32 ≤ x) (hb : Scale x 2 B) (hc : Scale x 1 C)
    (hd : Scale x 1 δ⁻¹) (hl : Scale x 2 L) (hj : Scale x 4 J)
    (hp : Scale x 1 (packing (1/192)))
    (hr : Scale x (-300) ρ) (ht : Scale x 0 (τ*(σ^12)⁻¹))
    (h₁ : Scale x (-300) (Real.exp (-(κ*L))))
    (h₂ : Scale x 0 (Real.exp (-(κ*L))*(σ^12)⁻¹)) :
    Scale x (-200) (variancePrice σ B C δ κ J L ρ τ) := by
  have hh : 2 ≤ x := hb.big
  have h₀ : Scale x 1 2 := Scale.fixed hh (by norm_num) hh
  have h₃ : Scale x 1 12 := Scale.fixed hh (by norm_num) (by linarith only [hx])
  have h₄ : Scale x 1 16 := Scale.fixed hh (by norm_num) (by linarith only [hx])
  have h₅ : Scale x 1 32 := Scale.fixed hh (by norm_num) hx
  have hs : Scale x 5 (statePrice B δ) := by
    rw [statePrice,div_eq_mul_inv]
    exact h₄.mul ((Scale.one hh).add (hb.mul hd) (by decide : (0:ℤ)<4) (by decide))
  have hd' : Scale x 8 (distancePrice B C δ) := by
    rw [distancePrice,div_eq_mul_inv]
    exact ((((h₅.mul hb.sq).mul hc).mul hd).add ((h₄.mul hb).mul hc) (by decide) (by decide))
  have ha : Scale x 18 (accuracy J B C δ) := ((h₀.mul hj).mul hs).mul hd'
  have hm : Scale x 15 (2*magnitude J B δ) := h₀.mul (hj.mul hs.sq)
  have he : Scale x (-281) (priceRare J B C δ κ L ρ) :=
    (ha.mul h₁).add (hm.mul hr) (by decide) (by decide)
  have he' : Scale x 19 (priceRare J B C δ κ L τ * (σ^12)⁻¹) := by
    unfold priceRare
    rw [add_mul,mul_assoc,mul_assoc (2*_)]
    exact (ha.mul h₂).add (hm.mul ht) (by decide) (by decide)
  have hd₀ : Scale x 5 (2*(32*L)+1) :=
    (h₀.mul (h₅.mul hl)).add (Scale.one hh) (by decide) (by decide)
  have hr₀ : Scale x 21 (Outer.Residual.row (32*L) 1) := by
    unfold Outer.Residual.row
    rw [show (4:ℕ)=2*2 by decide,pow_mul]
    exact hd₀.sq.sq.add hp (by decide) (by decide)
  have hr' : Scale x 63 (Outer.Residual.row (32*L) 1 ^ 3) := by
    rw [pow_succ]
    exact hr₀.sq.mul hr₀
  unfold variancePrice
  rw [mul_assoc (12*priceRare J B C δ κ L ρ)]
  exact ((h₃.mul he.sq).mul hr').add ((h₃.mul he).mul he') (by decide) (by decide)

end Critical.Shield.Method.Vary.Gauge.Shot

