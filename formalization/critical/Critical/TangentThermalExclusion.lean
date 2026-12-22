import Critical.TangentThermalWindows
import Critical.TangentThermalAllowance

noncomputable section
namespace Critical.Tangent.Cubic.Warm
open PAM4D FixedMass MeasureTheory Modes Filter Topology ProbabilityTheory Even
open Shield.Method.Vary.Gauge.Room
open scoped FixedMass InnerProductSpace ComplexConjugate NNReal
local instance thermalExclusionFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 480000
variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {N c d s θ A B D : ℝ} {p : Ends}
  {X Y : (ℕ → Ω) → ℂ} {U V : Tap → Slot (ℕ → Ω)}

local notation "ν₀" => (Seed.product P : Measure (ℕ → Ω))

/-- Exceptional samples may be discarded simultaneously at the price of
the point estimate and at the smaller price of a localized jump. -/
theorem exclusion_charge {h E : ℝ} (nh : 0 ≤ h) (ha : 0 ≤ A) (he : 0 ≤ E)
    (hu : E ≤ Real.exp (-(32*(h+512))*A)) {H : ℝ} (hh : 0 ≤ H) :
    Real.exp A^14*(Real.exp ((2*h+60)*A)*H*E^((1:ℝ)/(8:ℕ)-1/(128:ℕ))) ≤
      Real.exp (-320*A)*H := by
  rw [show (1:ℝ)/(8:ℕ)-1/(128:ℕ) = 15/128 by norm_num, mul_right_comm _ H,
    ← mul_assoc, ← mul_assoc, ← Real.exp_nat_mul, ← Real.exp_add]
  refine mul_le_mul_of_nonneg_right ?_ hh
  refine (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow he hu (by norm_num : (0:ℝ) ≤ 15/128))
      (Real.exp_pos _).le).trans ?_
  rw [← Real.exp_mul,← Real.exp_add,Real.exp_le_exp]
  push_cast
  linarith only [mul_nonneg nh ha, ha]

theorem exclusion_rates {H g : ℝ} (hn : 1 ≤ N) (hl : N ≤ A)
    (hg : 1 ≤ g*A) (hs : 0 < s) (hu : s ≤ 1) (hh : 0 ≤ H) :
    Real.exp (-320*A)*H ≤ reach N*H/s^3/4 ∧
    ∀ R, Real.exp (-320*A)*H ≤ insertionRate N*g^2*H/s^3/4*loss N c d s R := by
  have ha := hn.trans hl
  have hp := zero_lt_one.trans_le ha
  have hq := zero_lt_one.trans_le hn
  have hi := Real.add_one_le_exp (15*A)
  have he : Real.exp (-15*A) ≤ (1:ℝ)/4 := by
    rw [show -15*A = -(15*A) by ring,Real.exp_neg,one_div]
    exact inv_anti₀ (by norm_num) (by linarith only [hi,ha])
  have ht := le_div_self hh (pow_pos hs 3) (pow_le_one₀ hs.le (n:=3) hu)
  constructor
  · have hb : 1 ≤ reach N := Real.one_le_rpow hn (by norm_num)
    have h₀ := div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right hb hh) (pow_nonneg hs.le 3)
    rw [one_mul] at h₀
    exact (mul_le_mul_of_nonneg_right
      ((Real.exp_le_exp.mpr (by linarith only [ha] : -320*A ≤ -15*A)).trans he)
      hh).trans (by linarith only [ht.trans h₀])
  intro R
  have hu' : A ≤ Real.exp A := by linarith only [Real.add_one_le_exp A]
  have h₁ : Real.exp (-5*A) ≤ insertionRate N*g^2 := by
    have hg' : A⁻¹ ≤ g := (inv_le_iff_one_le_mul₀ hp).mpr hg
    unfold insertionRate
    rw [show -5*A = -((5:ℕ)*A) by norm_num,Real.exp_neg,Real.exp_nat_mul,
      show (Real.exp A^5)⁻¹ = (Real.exp A^3)⁻¹*(Real.exp A)⁻¹^2 by
        have := Real.exp_pos A; field_simp; ring]
    exact mul_le_mul (inv_anti₀ (by positivity)
      (pow_le_pow_left₀ hq.le (hl.trans hu') 3))
      (pow_le_pow_left₀ (by positivity) ((inv_anti₀ hp hu').trans hg') 2)
      (by positivity) (by positivity)
  have h₂ : Real.exp (-300*A) ≤ loss N c d s R := by
    unfold loss
    refine le_trans (Real.exp_le_exp.mpr ?_) (le_add_of_nonneg_left (by positivity))
    linarith only [hl]
  rw [show -320*A = -15*A + -5*A + -300*A by ring, Real.exp_add,Real.exp_add]
  refine (mul_le_mul_of_nonneg_right (mul_le_mul
    (mul_le_mul he h₁ (by positivity) (by norm_num)) h₂ (by positivity)
      (by unfold insertionRate; positivity)) hh).trans ?_
  refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_right
    (div_le_div_of_nonneg_right (le_div_self
      (by unfold insertionRate; positivity : 0 ≤ insertionRate N*g^2*H)
      (pow_pos hs 3) (pow_le_one₀ hs.le hu)) (by norm_num : (0:ℝ) ≤ 4))
    ((Real.exp_pos _).le.trans h₂))
  ring

end Critical.Tangent.Cubic.Warm
