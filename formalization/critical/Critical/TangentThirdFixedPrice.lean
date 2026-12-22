import Critical.TangentThirdFixedSum

noncomputable section
namespace Critical.Shield.Method.Vary.Gauge.Shot
open PAM4D FixedMass MeasureTheory Modes Readout Seed Trajectory.FirstContact
open Tangent Tangent.Match Trajectory.Body TwoLoop.Physical Outer.Modulation
open scoped FixedMass InnerProductSpace ComplexConjugate
local instance fixedImpulse : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 420000
local notation "I" => Grid 4
variable {Z : Type} [MeasurableSpace Z] {δ : ℝ}
local notation "e" => torusOperatorMode 1
local notation "H" => UnitTorusL2
local notation "Op" => UnitTorusOperator
variable {P : ProbabilityMeasure Z} {k : I} {C D r t : ℝ}
variable {x a b : ℝ} {m n l : ℤ}


open Tangent.Origin Filter Topology Outer.Residual Shield.Alarm.Mass

variable {B J L κ σ ρ τ : ℝ}


variable {A β : ℝ}





variable {U : ℝ}

/-- The differentiated cell uses the same rare-event estimate as the variance.
    Independent cuts cost only the last term of fixedCost. -/
structure FixedAllowance (x U B C δ κ J L ρ τ σ : ℝ) : Prop where
  velocity : magnitude J B δ ≤ x^20
  field : 256*Slope.price B δ ≤ x^20
  short : priceRare J B C δ κ L τ ≤ x^20*τ
  patch : Outer.Residual.fullPrice U B C δ*Real.exp (-(κ*L)) ≤ x^20*τ
  total : 3*fixedCost (x^20) (priceRare J B C δ κ L ρ) L τ σ ≤ x^(-120:ℤ)

theorem fixed_cubic_allowance (hx : 256 ≤ x) (hb : Scale x 2 B) (hc : Scale x 1 C)
    (hu : Scale x 1 U) (hd : Scale x 1 δ⁻¹) (hl : Scale x 2 L) (hj : Scale x 4 J)
    (hp : Scale x 1 (packing (1/192)))
    (hr : Scale x (-300) ρ) (ht : Scale x (-300) (τ*(σ⁻¹)^20))
    (h₁ : Scale x (-300) (Real.exp (-(κ*L))))
    (h₂ : Real.exp (-(κ*L)) ≤ τ) :
    FixedAllowance x U B C δ κ J L ρ τ σ := by
  have hh : 2 ≤ x := hb.big
  have px := hb.pos
  have hτ := (Real.exp_pos _).trans_le h₂
  have small {v : ℝ} (ha : 0 ≤ v) (hv : v ≤ 256) : Scale x 1 v :=
    Scale.fixed hh ha (hv.trans hx)
  have h₀ : Scale x 1 2 := small (by norm_num) (by norm_num)
  have h₄ : Scale x 1 16 := small (by norm_num) (by norm_num)
  have h₅ : Scale x 1 32 := small (by norm_num) (by norm_num)
  have h₆ : Scale x 1 256 := small (by norm_num) le_rfl
  have h₇ : Scale x 1 132 := small (by norm_num) (by norm_num)
  have hs : Scale x 5 (statePrice B δ) := by
    rw [statePrice,div_eq_mul_inv]
    exact h₄.mul ((Scale.one hh).add (hb.mul hd) (by decide : (0:ℤ)<4) (by decide))
  have hd' : Scale x 8 (distancePrice B C δ) := by
    rw [distancePrice,div_eq_mul_inv]
    exact ((((h₅.mul hb.sq).mul hc).mul hd).add ((h₄.mul hb).mul hc) (by decide) (by decide))
  have ha : Scale x 18 (accuracy J B C δ) := ((h₀.mul hj).mul hs).mul hd'
  have hm : Scale x 14 (magnitude J B δ) := hj.mul hs.sq
  have hm' := h₀.mul hm
  have he : Scale x (-281) (priceRare J B C δ κ L ρ) :=
    (ha.mul h₁).add (hm'.mul hr) (by decide) (by decide)
  have hprice : Scale x 6 (Slope.price B δ) := by
    rw [Slope.price,div_eq_mul_inv]
    exact hb.add (hb.sq.mul hd) (by decide) (by decide)
  have hnear : Scale x 12 (Outer.Residual.nearPrice U B C δ) :=
    ((hu.mul hs).add ((h₅.mul hb.sq).mul hc) (by decide : (1:ℤ)+5 < 7) (by decide)).mul hs
  have hfull : Scale x 13 (Outer.Residual.fullPrice U B C δ) :=
    ((h₆.mul hb.sq).mul hc).add hnear (by decide) (by decide)
  have hd₀ : Scale x 5 (2*(132*L)+1) :=
    (h₀.mul (h₇.mul hl)).add (Scale.one hh) (by decide) (by decide)
  have hr₀ : Scale x 21 (Outer.Residual.row (132*L) 1) := by
    unfold Outer.Residual.row
    rw [show (4:ℕ)=2*2 by decide,pow_mul]
    exact hd₀.sq.sq.add hp (by decide) (by decide)
  have hr' : Scale x 105 (Outer.Residual.row (132*L) 1 ^ 5) := by
    rw [show (5:ℕ)=2*2+1 by decide,pow_succ,pow_mul]
    exact hr₀.sq.sq.mul hr₀
  have h₈ {b : ℝ} {a : ℤ} (h : Scale x a b) (ha : a ≤ 20) : b ≤ x^20 := by
    rw [← zpow_natCast x 20]
    exact (h.widen ha).le
  refine ⟨h₈ hm (by decide),h₈ (h₆.mul hprice) (by decide),?_,
    mul_le_mul (h₈ hfull (by decide)) h₂ h₁.nn (by positivity),?_⟩
  · rw [priceRare]
    refine (add_le_add (mul_le_mul_of_nonneg_left h₂ ha.nn) le_rfl).trans ?_
    rw [← add_mul]
    exact mul_le_mul_of_nonneg_right
      (h₈ (ha.add hm' (by decide : (18:ℤ)<20) (by decide)) le_rfl) hτ.le
  have hM : Scale x 20 (x^20) := ⟨hh,by positivity,by rw [show (20:ℤ) = ((20:ℕ):ℤ) by rfl,zpow_natCast]⟩
  have h6 : Scale x 1 6 := small (by norm_num) (by norm_num)
  have h84 : Scale x 1 84 := small (by norm_num) (by norm_num)
  have h3 : Scale x 1 3 := small (by norm_num) (by norm_num)
  have hsum : Scale x (-121) (fixedCost (x^20) (priceRare J B C δ κ L ρ) L τ σ) := by
    unfold fixedCost
    rw [mul_assoc (84*_ * _ * _)]
    exact ((((h6.mul he).mul hM).mul hM).mul hr').add
      ((((h84.mul hM).mul hM).mul hM).mul ht) (by decide) (by decide)
  exact (h3.mul hsum).le

end Critical.Shield.Method.Vary.Gauge.Shot
