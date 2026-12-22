import Critical.TangentFlatSteps

/-! A constant envelope for simultaneous estimates on two radial meshes.
The point bound is tested at the enlarged height, and the scalar and
mean remainders are propagated in opposite directions. -/
noncomputable section
namespace Critical.Tangent.Match.Readings
open Filter Set
set_option maxHeartbeats 420000

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {p : Budget} {r : Readings E} {H : ℝ} {x : Velocity E}

structure Axis (r : Readings E) (p : Budget) (x : Velocity E) (H : ℝ) : Prop where
  size : 1 ≤ p.C
  first : r.D 0 x ≤ H/2
  origin : r.F 0 x ≤ 2*p.slack H
  target : |r.m p.J x| ≤ 2*p.slack H
  steps : ∀ i < p.J, r.StationaryStep p x H i
  remainder : ∀ i < p.J, 0 ≤ r.F i x
  kinetic : ∀ i < p.J, ‖r.z (i+1) x‖ ≤ 4*p.slack H
  covariance : ∀ i < p.J, p.R*(|r.b i x|/p.g) ≤ p.slack H

namespace Axis

variable (h : r.Axis p x H)
include h

theorem scalar (hh : 0 ≤ H) (i : ℕ) (hi : i ≤ p.J) : |r.m i x| ≤ 2*p.slack H := by
  induction hi using Nat.decreasingInduction with
  | self => exact h.target
  | of_succ j hj ih =>
    have hu := abs_sub_abs_le_abs_sub (r.m j x) (p.d j*r.m (j+1) x)
    rw [abs_mul,abs_of_nonneg (p.scale j hj).1] at hu
    linarith only [hu,(h.steps j hj).mass,p.flat_forcing h.size hh,ih,
      mul_le_mul_of_nonneg_right (p.flat_scale h.size hj).1 (abs_nonneg (r.m (j+1) x))]

theorem projected (hh : 0 ≤ H) (i : ℕ) (hi : i ≤ p.J) : r.F i x ≤ 2*p.slack H := by
  induction i with
  | zero => exact h.origin
  | succ j ih =>
    have hj : j < p.J := hi
    linarith only [(h.steps j hj).mean,p.flat_forcing h.size hh,ih hj.le,
      mul_le_mul_of_nonneg_right (p.flat_scale h.size hj).2 (h.remainder j hj)]

theorem contract (hh : 0 ≤ H) (hr : ∀ i ≤ p.J, r.D i x ≤ H) :
    ∀ i ≤ p.J, r.D i x ≤ H/2 := by
  rintro (_|i) hi
  · exact h.first
  have hj : i < p.J := hi
  have hp := p.flat_price (m:=r.m (i+1) x) (z:=‖r.z (i+1) x‖)
    hj hh (hr i hj.le) (h.remainder i hj) (h.covariance i hj)
  rw [abs_norm] at hp
  have ht := (h.steps i hj).point.trans hp
  have hv := add_le_add (add_le_add (h.scalar hh _ hi) (h.kinetic i hj))
    (h.projected hh i hj.le)
  have he : 0 ≤ p.slack H := div_nonneg hh (mul_nonneg (by norm_num) p.constant)
  linarith only [ht,mul_le_mul_of_nonneg_left hv p.constant,p.slack_cost (H:=H) h.size,
    le_mul_of_one_le_left he h.size,he]

end Axis

/-- A common test height is chosen after all unnormalised readings have
been fixed. The strict improvement of both families removes the enlargement. -/
theorem axes {r₁ r₂ : Readings E} {x₁ x₂ : Velocity E} {j k : ℕ}
    {σ q : ℝ} (hσ : 0 < σ) (hq : 0 < q)
    (Q : ℝ → Prop)
    (hQ : ∀ a ≥ σ,
      (∀ i ≤ j, r₁.D i x₁ ≤ q*a) → (∀ i ≤ k, r₂.D i x₂ ≤ q*a) → Q a)
    (hs : ∀ a > σ, Q a →
      (∀ i ≤ j, r₁.D i x₁ ≤ q*a) → (∀ i ≤ k, r₂.D i x₂ ≤ q*a) →
      ∃ p₁ p₂ : Budget, p₁.J = j ∧ p₂.J = k ∧
        r₁.Axis p₁ x₁ (q*a) ∧ r₂.Axis p₂ x₂ (q*a)) :
    Q σ ∧ (∀ i ≤ j, r₁.D i x₁ ≤ q*σ) ∧ (∀ i ≤ k, r₂.D i x₂ ≤ q*σ) := by
  let L₁ := (r₁.series x₁).largest j
  let L₂ := (r₂.series x₂).largest k
  let L := max L₁ L₂
  let a := max σ (L/q)
  have ha : σ ≤ a := le_max_left _ _
  have hb : L ≤ q*a := (div_le_iff₀' hq).mp (le_max_right _ _)
  have h₁ (i : ℕ) (hi : i ≤ j) : r₁.D i x₁ ≤ q*a :=
    ((r₁.series x₁).le_largest hi).trans ((le_max_left _ _).trans hb)
  have h₂ (i : ℕ) (hi : i ≤ k) : r₂.D i x₂ ≤ q*a :=
    ((r₂.series x₂).le_largest hi).trans ((le_max_right _ _).trans hb)
  have he := hQ a ha h₁ h₂
  suffices a = σ by rw [← this]; exact ⟨he,h₁,h₂⟩
  by_contra hne
  have hgt := lt_of_le_of_ne ha (Ne.symm hne)
  obtain ⟨p₁,p₂,rfl,rfl,hc₁,hc₂⟩ := hs a hgt he h₁ h₂
  have hH := mul_pos hq (hσ.trans hgt)
  have hlt : L ≤ q*a/2 := max_le
    ((r₁.series x₁).largest_le (hc₁.contract hH.le h₁))
    ((r₂.series x₂).largest_le (hc₂.contract hH.le h₂))
  have hl : a = L/q := max_eq_right (le_of_not_gt fun h => hne (max_eq_left h.le))
  have : q*a = L := by rw [hl,mul_div_cancel₀ _ hq.ne']
  linarith only [hH,hlt,this]

end Critical.Tangent.Match.Readings
