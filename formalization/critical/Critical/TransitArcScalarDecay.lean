import Critical.TransitArcScalarAdvance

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


theorem advance_decay (hn : 3 ≤ n) (ha : 0 < A) (hd : 0 ≤ D)
    (hm : Monotone tick) (hi : r ∈ Icc (tick i) (tick (i+1)))
    (hf : Each tick i m r y (fun j t => DifferentiableAt ℝ (Y j) t))
    (hv : Each tick i m r y (fun j t => tube (radiusTime t) p q * ‖deriv (Y j) t‖ ≤
      width (radiusTime t) n * (A + D * Real.exp (r-t))))
    (h₀ : tube (radiusTime r) p q * ‖Y i r‖ ≤ width (radiusTime r) n * D)
    (hj : Jumps p q tick Y i m fee) (hc : ∑ j ∈ Finset.Ico i m, fee j ≤ A) :
    Each tick i m r y (fun j t => tube (radiusTime t) p q * ‖Y j t‖ ≤
      width (radiusTime t) n * grow A D r t) := by
  have he (t : ℝ) (x : ℂ) (h : tube (radiusTime t) p q * ‖x‖ ≤
      width (radiusTime t) n * (A + D * Real.exp (r-t))) :
      ‖x‖ ≤ target p q A D r t / 4 := by
    rw [target,div_right_comm,le_div_iff₀ (tube_pos _ _ _),mul_comm ‖x‖]
    exact h.trans_eq (by unfold grow;ring)
  have he₀ : ‖Y i r‖ ≤ target p q A D r r / 4 := by
    apply he
    rw [sub_self,Real.exp_zero,mul_one]
    exact h₀.trans (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left ha.le)
      (width_pos (pos _) _).le)
  have hs : Each tick i m r y (fun j t => ‖deriv (Y j) t‖ ≤
      target p q A D r t / 4 + ‖Y j t‖ / 4) := by
    intro j h₁ t h₂ h₃
    refine le_trans (he t _ ?_) (le_add_of_nonneg_right (by positivity))
    exact hv j h₁ t h₂ h₃
  intro j h₁ t h₂ h₃
  rw [mul_comm,← le_div_iff₀ (tube_pos _ _ _)]
  exact (target_rising p q hn ha hd r).control hm hi
    (fun j h₁ t h₂ h₃ => (hf j h₁ t h₂ h₃).hasDerivAt)
    hs he₀ (hj.relative _ _ hc ha hd r) j h₁ t h₂ h₃

end Critical.Tangent.Cubic.Ordered
