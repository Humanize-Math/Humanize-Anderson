import Critical.OriginBounds
import Critical.OriginMatch

/-! Evaluate the differentiated lattice sums at the rounded
initial radius. All bounds hold uniformly in the chosen strip,
the smoothing anchor and the physical parameters. -/
noncomputable section
namespace Critical.Tangent.Origin
open Filter Topology
set_option maxHeartbeats 370000

variable {N A L θ g t C H J ℓ M d w a : ℝ}

open PAM4D FixedMass Modes TwoLoop TwoLoop.Return
variable {φ : UnitTorusMollifier} {Q G : KineticMatrix} {ε c : ℝ}


open Radii
def Window (φ : UnitTorusMollifier) (J C N : ℝ) : Prop :=
  ∀ {A θ L g c d : ℝ} {Q G : KineticMatrix}, Fit N A θ → A ≤ L → L ≤ A+1 →
    0 < g → g^2*N ≤ 64 → |c-1| ≤ 2*J*g^2/(Real.exp (-L))^2 →
    matrixCube Q (2/Real.sqrt N) → matrixCube G (2/Real.sqrt N) →
    0 < d → d ≤ 1 → d*Real.sqrt G.det = d₀ →
    let ℓ := stretch N A θ L
    Small (root N) g ℓ ∧
      (contractions φ Q (Real.exp (-L)) ℓ c).Bounds C (root N) g ℓ d

theorem window (φ : UnitTorusMollifier) :
    ∀ᶠ C in atTop, ∀ J, ∀ᶠ N in atTop, Window φ J C N := by
  obtain ⟨H,hH,hh⟩ := initial_series φ
  filter_upwards [eventually_ge_atTop (32:ℝ),eventually_ge_atTop (10*H)] with C hc hC
  intro J
  filter_upwards [hh,grows.eventually (eventually_ge_atTop (C+2)),
    grows.eventually (eventually_ge_atTop (Real.exp 1)),
    grows.eventually (eventually_ge_atTop (2*J))] with N hN h₁ h₂ h₃
  intro A θ L g c d Q G p hl hu hg hq hm hQ hG hd hd' he ℓ
  have hn := zero_lt_one.trans p.positive
  have hL := p.low.trans hl
  have hs : Small (root N) g ℓ := small p hl hu (by linarith only [hc,h₁]) h₂ hg hq
  have hr : ℓ^6 ≤ Real.sqrt N := by
    rw [← fifty hn]
    exact (pow_le_pow_left₀ (zero_le_one.trans hs.lower) hs.upper 6).trans
      ((pow_mul (root N) 2 6).ge.trans (pow_le_pow_right₀ hs.unit (by decide : 2*6 ≤ 50)))
  have ht := hN hL hs.lower hr hQ hG hd hd' he
  refine ⟨hs,contract_bounds ht hH hc hC h₁ hs (Real.exp_pos _) ?_ ?_ ?_⟩
  · rw [Real.exp_neg]
    have h₄ := (pow_le_pow_right₀ hs.unit (by decide : 2 ≤ 100)).trans_eq (hundred hn)
    exact inv_anti₀ (by have := hs.unit; positivity)
      (h₄.trans (by linarith only [hL,Real.add_one_le_exp L]))
  · rw [square hn]
    exact p.smoothing hl hu
  exact hm.trans (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_right h₃ (sq_nonneg _)) (sq_nonneg _))

end Critical.Tangent.Origin
