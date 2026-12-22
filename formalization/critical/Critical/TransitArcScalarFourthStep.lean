import Critical.TransitArcScalarTiersSpeed
import Critical.TransitArcScalarDecay

noncomputable section
namespace Critical.Tangent.Cubic.Ordered
open PAM4D FixedMass MeasureTheory Modes Filter Topology Set
open scoped FixedMass InnerProductSpace ComplexConjugate
set_option maxHeartbeats 320000
local notation "I" => PAM4D.Grid 4
variable {ι : Type} [Fintype ι]
variable {s r y A D : ℝ} (p q : ι → I)
open Shield.Alarm.Mass (radiusTime pos)
open Warm (leg leg_pos)
open Feed (Rising Each relativeJumps)

variable {tick fee : ℕ → ℝ} {Y : ℕ → ℝ → ℂ} {i m : ℕ}
local notation "n" => Fintype.card ι



variable {H g x : ℝ}

def fourthLimit (H g x r t : ℝ) :=
  grow (4*H^5*(x*g^2)) (4*H^3*x) r t

theorem fourth_price (hh : 1 ≤ H) (hg : 0 < g) (hu : g ≤ 1) (hx : 0 < x)
    (r t : ℝ) :
    H*x ≤ 4*H^3*x ∧ H^3*(x*g^2) ≤ 4*H^5*(x*g^2) ∧
    refined H g (x*g) r t ≤ 4*H^5*(x*g^2) + 4*H^3*x*Real.exp (r-t) := by
  have hp := zero_lt_one.trans_le hh
  have h₁ : H ≤ H^3 := le_self_pow₀ hh (by decide)
  have h₂ : H^3 ≤ H^5 := pow_le_pow_right₀ hh (by decide)
  refine ⟨mul_le_mul_of_nonneg_right (by linarith only [h₁,hp]) hx.le,
    mul_le_mul_of_nonneg_right (by linarith only [h₂,show 0 ≤ H^3 by positivity])
      (by positivity),?_⟩
  unfold refined grow
  linarith only [mul_le_mul_of_nonneg_right hu (by positivity : 0 ≤ H^3*x*Real.exp (r-t))]

theorem fourth_step (hn : n = 4) (hh : 1 ≤ H) (hg : 0 < g) (hu : g ≤ 1) (hx : 0 < x)
    (hm : Monotone tick) (hi : r ∈ Icc (tick i) (tick (i+1)))
    (hf : Each tick i m r y (fun j t => DifferentiableAt ℝ (Y j) t))
    (hv : Each tick i m r y (fun j t => tube (radiusTime t) p q * ‖deriv (Y j) t‖ ≤
      width (radiusTime t) 4 * refined H g (x*g) r t))
    (h₀ : tube (radiusTime r) p q * ‖Y i r‖ ≤ width (radiusTime r) 4 * (H*x))
    (hj : Jumps p q tick Y i m fee)
    (hc : ∑ j ∈ Finset.Ico i m, fee j ≤ H^3*(x*g^2)) :
    Each tick i m r y (fun j t => tube (radiusTime t) p q * ‖Y j t‖ ≤
      width (radiusTime t) 4 * fourthLimit H g x r t) := by
  have hp := zero_lt_one.trans_le hh
  obtain ⟨hb,ha,_⟩ := fourth_price hh hg hu hx r r
  simp only [← hn] at hv h₀ ⊢
  refine advance_decay p q (by omega) (by positivity) (by positivity) hm hi hf ?_
    (h₀.trans (mul_le_mul_of_nonneg_left hb (width_pos (pos _) _).le)) hj (hc.trans ha)
  intro j hj t ht he
  exact (hv j hj t ht he).trans (mul_le_mul_of_nonneg_left
    (fourth_price hh hg hu hx r t).2.2 (width_pos (pos _) _).le)

end Critical.Tangent.Cubic.Ordered
