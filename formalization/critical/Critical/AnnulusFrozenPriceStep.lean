import Critical.AnnulusFrozenGateSum

noncomputable section
namespace Critical.Tangent.Even
open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal
set_option maxHeartbeats 230000

variable {α V : Type} [m₀ : MeasurableSpace α] [NormedAddCommGroup V]
  {μ : Measure α} {p : ℕ} {f : α → V} {B C : ℝ} {E : Set α}

open Critical.Shield.Alarm.OffBall
open PAM4D FixedMass
open scoped FixedMass
local instance annulusFrozenPriceStepInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩


variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
    {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
    {ρ a b r c : ℝ} {X Y : (ℕ → Ω) → ℝ}
local notation "ν₀" => (Seed.product P : Measure (ℕ → Ω))

namespace Pieces

open Turn

theorem Allowance.mono {δ a' b' r' δ' : ℝ} (h : Allowance W ρ p X a b r δ)
    (ha : a ≤ a') (hb : b ≤ b') (hr : r ≤ r') (hd : δ ≤ δ') :
    Allowance W ρ p X a' b' r' δ' := by
  obtain ⟨F,D,hF,hD,hq⟩ := h
  exact ⟨F,D,hF.mono ha hb hr,hD.mono hd,hq⟩

private theorem base_pair {A x : ℝ} (ha : 4 ≤ A) (hx : 0 ≤ x) :
    pairFee (A^2) x ≤ A^4*x := by
  have hh : stop ≤ 2 := by unfold stop; linarith only [Real.pi_le_four]
  have h₀ : 0 ≤ A := by linarith
  have h₁ : 4 ≤ A^4 := by nlinarith only [ha,le_self_pow₀ (show 1 ≤ A by linarith) (by decide : 4 ≠ 0)]
  have h₂ : 8*A^2 ≤ A^4 := by
    have hu : 8 ≤ A^2 := by nlinarith only [ha]
    nlinarith only [mul_le_mul_of_nonneg_right hu (sq_nonneg A)]
  rw [pairFee,mul_max_of_nonneg _ _ (by norm_num)]
  refine max_le ?_ ?_
  · nlinarith only [mul_le_mul_of_nonneg_right h₁ hx]
  nlinarith only [mul_le_mul_of_nonneg_right h₂ hx,
    mul_le_mul_of_nonneg_right hh (show 0 ≤ A^2*x by positivity)]

theorem pair_price {A x : ℝ} (ha : 4 ≤ A) (hx : 0 ≤ x) (q : ℕ) :
    A^q * pairFee (A^2) x ≤ A^(q+4)*x := by
  rw [pow_add,mul_assoc]
  exact mul_le_mul_of_nonneg_left (base_pair ha hx) (pow_nonneg (by linarith) _)

theorem loss_price (q : ℕ) (H : ℝ) :
    ∀ᶠ A : ℝ in atTop, ∀ {x : ℝ}, 0 ≤ x →
      A^q * pairLoss A (A^2) x ≤ A^(q+4)*x + Real.exp (-H*A) := by
  filter_upwards [eventually_ge_atTop (4:ℝ),eventually_ge_atTop (4*noisePrice),
    eventually_ge_atTop (1024*(q+11+H))] with A ha hu hl
  intro x hx
  have hp : 1 ≤ A := by linarith
  have h0 := zero_lt_one.trans_le hp
  rw [pairLoss,mul_add]
  refine add_le_add ((mul_le_mul_of_nonneg_left (show 2*x + A^2*(stop*(2*x)) ≤
      pairFee (A^2) x from ?_) (by positivity : 0 ≤ A^q)).trans (pair_price ha hx q)) ?_
  · unfold pairFee
    exact (add_le_add (le_max_left _ _) (le_max_right _ _)).trans_eq (two_mul _).symm
  have hs : stop ≤ 2 := by unfold stop; linarith only [Real.pi_le_four]
  have hg := standard_bound.pos
  have he : A ≤ Real.exp A := (le_add_of_nonneg_right zero_le_one).trans (Real.add_one_le_exp _)
  have hc : primitiveCap A * noisePrice ≤ Real.exp A * Real.exp (10*A) := by
    unfold primitiveCap
    nlinarith only [mul_le_mul_of_nonneg_right (hu.trans he) (Real.exp_pos (10*A)).le,
      mul_le_mul_of_nonneg_right hs (show 0 ≤ Real.exp (10*A)*noisePrice by positivity)]
  rw [← mul_assoc (primitiveCap A)]
  refine (mul_le_mul (pow_le_pow_left₀ h0.le he q)
    (mul_le_mul_of_nonneg_right hc (Real.exp_pos _).le)
    (by have := primitiveCap_nn A; positivity) (by positivity)).trans ?_
  rw [← Real.exp_nat_mul,← Real.exp_add,← Real.exp_add,← Real.exp_add,Real.exp_le_exp]
  have ht := mul_le_mul_of_nonneg_right hl h0.le
  have hv := pow_le_pow_right₀ hp (by decide : 2 ≤ 4)
  linarith only [ht,hv]

end Pieces
end Critical.Tangent.Even
