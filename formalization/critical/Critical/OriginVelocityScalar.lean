import Critical.OriginVelocityRate

noncomputable section
namespace Critical.Shield.Method.Vary.Gauge.Shot
open PAM4D FixedMass MeasureTheory Modes Readout Seed Trajectory.FirstContact
open Tangent Tangent.Match Trajectory.Body TwoLoop.Physical Outer.Modulation
open scoped FixedMass InnerProductSpace ComplexConjugate
local instance ovScalar : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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




theorem price_limit (hb : 0 < β) (hu : β ≤ 1) (hk : 0 < κ)
    (hB : 0 ≤ B) (hC : 0 ≤ C) :
    ∀ᶠ A in atTop, ∀ {σ : ℝ}, Real.exp (-2*A) ≤ σ →
      variancePrice σ (B*A) C β κ (allowance β A^4) (A^2)
        (allowance β A ^ (-300:ℤ)) (Real.exp (-32*A)) ≤ (allowance β A ^ (-100:ℤ))^2 := by
  have ht := allowance_top hb
  filter_upwards [allowance_length hb,distant_rare hb hu hk,ht.eventually (eventually_ge_atTop B),
    ht.eventually (eventually_ge_atTop C),ht.eventually (eventually_ge_atTop β⁻¹),
    ht.eventually (eventually_ge_atTop (packing (1/192))),ht.eventually (eventually_ge_atTop 32)]
    with A hA he h₀ h₁ h₂ h₃ h₄
  intro σ hs
  have hx := hA.big
  have hh : Scale (allowance β A) 1 (packing (1/192)) :=
    Scale.fixed hx (tsum_nonneg fun _ => by unfold shell;positivity) h₃
  have hJ : Scale (allowance β A) 4 (allowance β A ^ 4) :=
    ⟨hx,by have := hA.pos; positivity,by rw [show (4:ℤ) = ((4:ℕ):ℤ) by rfl,zpow_natCast]⟩
  have hr : Scale (allowance β A) (-300) (allowance β A ^ (-300:ℤ)) :=
    ⟨hx,by have := hA.pos; positivity,le_rfl⟩
  obtain ⟨ha,hb',hc⟩ := he hs
  rw [sq (allowance β A ^ (-100:ℤ)),← zpow_add₀ hA.pos.ne']
  exact (variance_scale h₄ ((Scale.fixed hx hB h₀).mul hA)
    (Scale.fixed hx hC h₁) (Scale.fixed hx (inv_nonneg.mpr hb.le) h₂) hA.sq hJ hh hr hb' ha hc).le

theorem length_rate (hb : 0 < β) :
    ∀ᶠ N in atTop, ∀ {A : ℝ}, N ≤ A → allowance β A ^ (-100:ℤ) ≤ root N ^ (-200:ℤ) := by
  filter_upwards [allowance_poly hb 1 1,eventually_ge_atTop (1:ℝ)] with N h₀ hn
  intro A hN
  have hp := zero_lt_one.trans_le hn
  have ht : root N^2 ≤ allowance β A := by
    have hh : root N^2 ≤ N := by
      unfold root
      rw [← Real.rpow_mul_natCast hp.le]
      exact (Real.rpow_le_rpow_of_exponent_le hn (by norm_num : (1/100:ℝ)*(2:ℕ) ≤ 1)).trans_eq
        (Real.rpow_one _)
    have h₁ : N ≤ allowance β N := by simpa only [one_mul,pow_one] using h₀
    exact hh.trans (h₁.trans (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hN (by positivity))))
  have hx : 0 < root N := Real.rpow_pos_of_pos hp _
  rw [show (-200:ℤ) = 2 * (-100:ℤ) by decide, zpow_mul, zpow_ofNat]
  rw [zpow_neg,zpow_neg,zpow_ofNat,zpow_ofNat]
  rw [← one_div]
  exact one_div_le_one_div_of_le (by positivity) (pow_le_pow_left₀ (sq_nonneg _) ht 100) |>.trans_eq (by rw [one_div])

end Critical.Shield.Method.Vary.Gauge.Shot

